module

public import Statement
public import Proofs.ClockProfile

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Frozen observables with a prescribed vertical derivative at contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}
variable {Φ : Surface ℝ}

structure Test (S : Shot s) (Φ : Surface ℝ) (r T K κ : ℝ) : Prop where
  pos : 0 < K
  smooth : ∀ x ∈ Icc S.left (S.D.X T), ∀ m ∈ Icc 0 r, ContDiffAt ℝ 2 (slice Φ 0) (x,m)
  lip : ∀ x ∈ Icc S.left (S.D.X T), ∀ m ∈ Icc 0 r, ∀ y ∈ Icc 0 r,
    |Φ 0 x m - Φ 0 x y| ≤ K * |m-y|
  axis : HasDerivAt (Φ 0 S.D.P.b) κ 0

def linear : Surface ℝ := fun _ _ m => m

theorem linear_test (S : Shot s) (r T : ℝ) : Test S linear r T 1 1 :=
  ⟨one_pos,fun _ _ _ _ => contDiffAt_snd,fun _ _ _ _ _ _ => by simp [linear],hasDerivAt_id' _⟩

theorem Delay.test (h : P.Delay S G r R Q T H) :
    ∃ K, Test S (P.observable G) r T K (P.slope S S.D.P.b) := by
  obtain ⟨ρ,hρ,C,_,hv⟩ := h.setting.amplitude
  obtain ⟨K,hK,hk⟩ := hv.vertical_lip hρ
  refine ⟨K,hK,fun _ hx _ hm => hv.slice_at (left_mem_Icc.mpr hρ.le) (h.full hx)
    (Icc_subset_Icc_left (neg_nonpos.mpr h.radius.le) hm),
    fun _ hx _ hm _ hy => ?_,h.setting.axis _ (h.full ⟨h.channel.left.le,h.channel.right.le⟩)⟩
  rw [← Real.norm_eq_abs]
  exact hk _ (h.full hx) _ hm _ hy

def disparity (G : Graph s) (S : Shot s) (Φ : Surface ℝ) (e d x : ℝ) :=
  Φ 0 x (S.m e d x) - Φ 0 x (G.branch S x)

def scaledTest (G : Graph s) (S : Shot s) (Φ : Surface ℝ) (e d u : ℝ) :=
  S.jac e u * (disparity G S Φ e d (S.point e u)/S.height e)

def segment (G : Graph s) (S : Shot s) (Φ : Surface ℝ) (e d x y : ℝ) :=
  (∫ z in x..y, disparity G S Φ e d z) / S.w e ^ (1+S.power)

namespace Test
variable (ht : Test S Φ r T K κ)
include ht

theorem continuous (hv : G.Traverse S r T H e d t) :
    ContinuousOn (disparity G S Φ e d) (Icc S.left (S.D.X t)) := by
  intro x hx
  have he := hv.within hx
  have hc := hv.channel
  have hm := (ht.smooth _ he _ (Ioo_subset_Icc_self (hv.bounded _ hx))).continuousAt
  have hh := (ht.smooth _ he _ (hc.column he).mem).continuousAt
  exact (show ContinuousAt (disparity G S Φ e d) x from
    (hm.comp (f := fun z => (z,S.m e d z)) (continuousAt_id.prodMk (hv.diff hx).continuousAt)).sub
    (hh.comp (f := fun z => (z,G.branch S z))
      (continuousAt_id.prodMk (hc.continuous _ he)))).continuousWithinAt

theorem bound (hv : G.Traverse S r T H e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    |disparity G S Φ e d x| ≤ K * (S.m e d x - G.branch S x) := by
  have hi := hv.within hx
  have hh := ht.lip _ hi _ (Ioo_subset_Icc_self (hv.bounded _ hx)) _ (hv.channel.column hi).mem
  rwa [abs_of_pos (sub_pos.mpr (hv.barrier hx))] at hh

theorem scaled_bound (hv : G.Traverse S r T H e d t) (hu : S.w e*u ∈ Icc (-S.T₁) t)
    (hj : |S.jac e u| ≤ N) :
    |scaledTest G S Φ e d u| ≤ N*K*S.innerAmplitude e d u := by
  have hx := hv.channel.stage.point_in (hv.channel.strip.time hv.time) hu
  have hh := (ht.bound hv hx).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (hv.channel.column (hv.within hx)).mem.1) ht.pos.le)
  have hn := (abs_nonneg _).trans hj
  have hp := S.height_pos hv.eps
  rw [scaledTest,abs_mul,abs_div,abs_of_pos hp,innerAmplitude,mul_assoc,← mul_div_assoc K]
  exact mul_le_mul hj (div_le_div_of_nonneg_right hh hp.le) (by positivity) hn

theorem secant_at (hc : G.Channel S r T H) :
    Tendsto (fun z : Plane => dslope (Φ 0 z.1) (G.branch S z.1) z.2) (𝓝 (S.D.P.b,0)) (𝓝 κ) := by
  have hx : S.D.P.b ∈ Icc S.left (S.D.X T) := ⟨hc.left.le,hc.right.le⟩
  have hh := (secant_branch (hc.continuous _ hx)
    (ht.smooth _ hx _ (hc.column hx).mem)).tendsto
  rw [branch_zero G S le_rfl,dslope_same,ht.axis.deriv] at hh
  exact hh

end Test


namespace Rescaled
variable (h : P.Rescaled S G r R Q T H ε₀ τ₀ J)
include h

theorem scaled_limit (ht : Test S Φ r T K κ) (hu : S.J u < J) :
    Tendsto (fun i => scaledTest G S Φ (ε₀ i) (AtHit S ε₀ τ₀ i) u)
      atTop (𝓝 (κ * difference S J u)) := by
  have hs := (ht.secant_at h.delay.channel).comp
    (((h.stage.point_limit u).comp h.eps).prodMk_nhds (h.amplitude_null hu))
  have hd := (h.amplitude hu).sub ((h.delay.branch_limit u).comp h.eps)
  have hh := ((h.stage.jac_limit u).comp h.eps).mul (hs.mul hd)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.traverse,h.before hu] with i hv hi
  have ha := hv.barrier (h.stage.point_in (h.delay.strip.time hv.time) hi)
  dsimp only [Function.comp_apply,innerAmplitude,scaledTest,disparity]
  rw [dslope_of_ne _ ha.ne',slope_def_field,← sub_div,← mul_div_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr ha).ne']

theorem dominate (ht : Test S Φ r T K κ) (hb : S.J b < J) :
    ∃ L > 0, ∀ᶠ i in atTop, ∀ u, S.w (ε₀ i)*u ∈ Icc (-S.T₁) (S.w (ε₀ i)*b) →
      |scaledTest G S Φ (ε₀ i) (AtHit S ε₀ τ₀ i) u| ≤ L * S.innerExp u := by
  obtain ⟨N,hN,hn⟩ := h.stage.jac_bound
  obtain ⟨M,hM,hm⟩ := h.bound hb
  refine ⟨N*K*M,mul_pos (mul_pos hN ht.pos) hM,?_⟩
  filter_upwards [hm,h.traverse,h.before hb] with i hi hv hh u hu
  have ha := Icc_subset_Icc_right hh.2 hu
  have hx := Icc_subset_Icc_right (h.delay.strip.time hv.time).2 ha
  rw [mul_assoc]
  exact (ht.scaled_bound hv ha (hn _ hx)).trans
    (mul_le_mul_of_nonneg_left (hi _ hu) (mul_pos hN ht.pos).le)

end Rescaled
end Timer
end ReturnLaws
