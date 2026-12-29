module

public import Statement
public import Proofs.GraphForce

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Absorbing the nonlinear tracking term in a decreasing weight -/

set_option synthInstance.maxHeartbeats 180000
namespace Lyapunov
variable {s p : ℕ} {A B : ℝ → Op s} {f g : ℝ → Vec s} {W : ℝ → ℝ}
    {a b e x K L ξ : ℝ}

def absorbed (K L : ℝ) := 2 * response K 4 L

theorem absorbed_pos (hk : 0 < K) (hl : 0 ≤ L) : 0 < absorbed K L := by
  have := gain_pos hk
  unfold absorbed response
  positivity

theorem Ready.absorb (h : Ready A a b e K) (hd : Driven A B f g a b e K)
    (hw : Guard W a b e K) (hl : 0 ≤ L) (ha : ‖f a‖ ≤ 4*W a)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ tolerance K/2 * ‖f t‖ + L*W t) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ absorbed K L * W x := by
  have hk := h.1.pos
  have h₀ := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hc : ContinuousOn f (Icc a b) := fun _ hy => (hd.eqn _ hy).continuousWithinAt
  have hr : ContinuousOn (fun y => ‖f y‖ / W y) (Icc a b) :=
    hc.norm.div hw.cont (fun _ hy => (hw.pos _ hy).ne')
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a,h₀⟩ hr
  let M := ‖f y‖ / W y
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (hw.pos _ hy).le
  have hf (t) (ht : t ∈ Icc a b) : ‖f t‖ ≤ M*W t := (div_le_iff₀ (hw.pos _ ht)).mp (hm ht)
  have ht := tolerance_pos hk
  have hh : M ≤ response K 4 (tolerance K/2 * M + L) := by
    apply (div_le_iff₀ (hw.pos _ hy)).mpr
    refine h.robust hd hw (by norm_num) (by positivity) ha ?_ hy
    intro t h'
    rw [add_mul,mul_assoc]
    exact (hg _ h').trans (add_le_add (mul_le_mul_of_nonneg_left (hf _ h') (by positivity)) le_rfl)
  have h₁ : response K 4 (tolerance K/2 * M + L) = M/2 + response K 4 L := by
    have := gain_pos hk
    unfold response tolerance
    field_simp
    ring
  exact (hf _ hx).trans (mul_le_mul_of_nonneg_right (by unfold absorbed; linarith only [hh,h₁])
    (hw.pos _ hx).le)

def decayFactor (ξ e a x : ℝ) := Real.exp (-ξ*(x-a)/e)

theorem decayFactor_pos (ξ e a x : ℝ) : 0 < decayFactor ξ e a x := Real.exp_pos _

theorem decayFactor_slow (ξ a x : ℝ) (he : 0 < e) :
    LowerSlope (decayFactor ξ e a) x e ξ := by
  have hd : HasDerivAt (decayFactor ξ e a) (-ξ/e * decayFactor ξ e a x) x := by
    unfold decayFactor
    convert ((((hasDerivAt_id' x).sub_const a).const_mul (-ξ)).div_const e).exp using 1
    ring
  exact ⟨(decayFactor_pos _ _ _ _).le,_,hd,le_of_eq (by field_simp)⟩

theorem decayFactor_guard (he : 0 < e) (hk : 0 < K) (hp : 1 ≤ p) (ha : 0 < W a)
    (hw : ∀ x ∈ Icc a b, LowerSlope W x e (budget K p)) :
    Guard (fun t => W t * decayFactor (budget K p) e a t) a b e K := by
  refine guard_of_lower he (mul_pos ha (decayFactor_pos _ _ _ _)) ?_
  intro t ht
  apply ((hw t ht).mul (decayFactor_slow _ a t he)).mono
  have hh : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [← budget_mul K p]
  nlinarith only [mul_le_mul_of_nonneg_right hh (budget_pos hk p).le]

end Lyapunov


set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
open Shot Lyapunov

def smallGain (K L δ : ℝ) := ((1+2*K)*(2*K))*(K*δ) ≤ tolerance L/2

theorem small_gain (K : ℝ) (hl : 0 < L) : Small fun δ => smallGain K L δ := by
  have ht : Tendsto (fun δ => ((1+2*K)*(2*K))*(K*δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ScaleLimit.id_zero.const_mul K).const_mul ((1+2*K)*(2*K))
  exact (ht.eventually (gt_mem_nhds (half_pos (tolerance_pos hl)))).mono fun _ hv => hv.le

def crossTerm (K L J : ℝ) :=
  (((1+2*K)*(2*K))+K*(2*K)*J)*absorbed L 0

/-- The local conditions used by the estimates on a stopped segment. -/
structure TrackingInterval (G : Graph s) (S : Shot s) (e d a b r K L H J : ℝ) : Prop where
  segment : S.Segment a b e d r K L H
  site : ∀ x ∈ Icc a b, G.Site S e x (S.m e d x) J
  bound : 0 < J
  gain : smallGain K L S.δ
  order : 1 ≤ S.D.p

namespace TrackingInterval
variable (h : G.TrackingInterval S e d a b r K L H J)
include h

theorem meet (hx : x ∈ Icc a b) : G.Meeting S e d x r K L H J :=
  ⟨h.segment.station _ hx,h.segment.thin,h.segment.loose hx,(h.segment.sharp hx).m,
    (h.segment.sharp hx).j,h.site _ hx⟩

theorem factor_bound (hx : x ∈ Icc a b) :
    ((1+2*K)*(2*K))*S.m e d x ≤ tolerance L/2 := by
  have hk := (h.meet hx).station.box.pos
  exact (mul_le_mul_of_nonneg_left (h.segment.weight hx).2 (by positivity)).trans h.gain

theorem column (hx : x ∈ Icc a b) :
    ‖G.offset S e d x‖ ≤ absorbed L 0 *
      (S.m e d x * decayFactor (Lyapunov.budget L S.D.p) e a x) := by
  have ha := h.meet (left_mem_Icc.mpr (hx.1.trans hx.2))
  have hd : Driven S.D.fixed (S.D.P.damper e) (G.offset S e d) (G.drive S e d) a b e L :=
    ⟨fun _ ht => (h.meet ht).derivative.hasDerivWithinAt,fun _ ht => (h.meet ht).station.box.near⟩
  have hw := decayFactor_guard (b := b) ha.pos h.segment.metric.1.pos h.order ha.m
    (fun _ ht => (h.meet ht).loose.m_slow (h.meet ht).station h.segment.thin)
  refine h.segment.metric.absorb hd hw le_rfl ?_ ?_ hx
  · simpa [decayFactor] using ha.initial
  intro t ht
  rw [zero_mul,add_zero]
  exact (h.meet ht).drive_bound.trans
    (mul_le_mul_of_nonneg_right (h.factor_bound ht) (norm_nonneg _))

theorem cross_pos : 0 < crossTerm K L J := by
  have hk := zero_lt_one.trans_le h.segment.thin.large
  have hl := absorbed_pos h.segment.metric.1.pos (le_refl 0)
  have hj := h.bound
  unfold crossTerm
  positivity

theorem variation (hx : x ∈ Icc a b) :
    ‖G.offset₁ S e d x‖ ≤ absorbed L (crossTerm K L J) *
      (S.j e d x * decayFactor (Lyapunov.budget L S.D.p) e a x) := by
  have ha := h.meet (left_mem_Icc.mpr (hx.1.trans hx.2))
  have hd : Driven S.D.fixed (S.D.P.damper e) (G.offset₁ S e d) (G.drive₁ S e d) a b e L :=
    ⟨fun _ ht => (h.meet ht).derivative₁.hasDerivWithinAt,fun _ ht => (h.meet ht).station.box.near⟩
  have hw := decayFactor_guard (b := b) ha.pos h.segment.metric.1.pos h.order ha.j
    (fun _ ht => (h.meet ht).loose.j_slow (h.meet ht).station h.segment.thin)
  refine h.segment.metric.absorb hd hw h.cross_pos.le ?_ ?_ hx
  · simpa [decayFactor] using ha.initial₁
  intro t ht
  have hk := ha.station.box.pos
  have hj := (h.meet ht).j
  have hJ := h.bound
  have hl := absorbed_pos h.segment.metric.1.pos (le_refl 0)
  have hp := decayFactor_pos (Lyapunov.budget L S.D.p) e a t
  have hc := (h.column ht).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hp.le (h.meet ht).small) hl.le)
  refine (h.meet ht).drive_bound₁.trans (add_le_add
    (mul_le_mul_of_nonneg_right (h.factor_bound ht) (norm_nonneg _)) ?_)
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by unfold crossTerm; ring)


theorem early (hx : x ∈ Icc a b) :
    S.m e d x * decayFactor (Lyapunov.budget L S.D.p) e a x ≤ S.m e d a := by
  have hu := oriented_exp (g := S.m e d) (ξ := -Lyapunov.budget L S.D.p)
    abs_one h.segment.metric.2.1 (a := a) (b := b) ?_
    (left_mem_Icc.mpr (hx.1.trans hx.2)) hx (by simpa using hx.1)
  · apply (mul_le_mul_of_nonneg_right hu (decayFactor_pos _ _ _ _).le).trans_eq
    rw [decayFactor,mul_assoc,← Real.exp_add,show
      - -Lyapunov.budget L S.D.p * (1*(x-a))/e +
        -Lyapunov.budget L S.D.p * (x-a)/e = 0 by ring,Real.exp_zero,mul_one]
  intro t ht
  have hh := h.meet ht
  have hs := hh.station
  have h₁ := (hs.box.test (S.source e d t)).trans ((mul_le_mul_of_nonneg_right
    (show K ≤ 1+K by linarith) (norm_nonneg _)).trans (hh.loose.source hs hh.thin))
  rw [pow_succ,← mul_assoc] at h₁
  have h₂ := (abs_le.mp (h₁.trans (mul_le_mul_of_nonneg_right
    (hh.thin.loss hh.m.le hs.ceiling) hh.m.le))).2
  refine ⟨_,hs.axes.m_deriv.hasDerivWithinAt,?_⟩
  rw [mul_one,← mul_assoc,mul_one_div_cancel hh.pos.ne',one_mul]
  linarith only [h₂,mul_le_mul_of_nonneg_right (abs_le.mp hs.box.rate).2 hh.m.le]

end TrackingInterval
end Graph
end ReturnLaws

