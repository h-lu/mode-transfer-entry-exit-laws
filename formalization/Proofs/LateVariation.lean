module

public import Statement
public import Proofs.LatePrimitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The variation with the physical normalization at the frozen level -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

theorem Trace.log_start (h : G.Trace S r H C ξ e d) (ht : S.Hit e d t) (he : e ≤ 1/2) :
    |Real.log (quotientJ S e d S.left)| ≤ (2 + (S.D.p+1:ℝ)*2)*e := by
  have hx := left_mem_Icc.mpr (h.stage.span (Ioc_subset_Icc_self ht.1)).1
  have hq := h.tracks _ (.inl ht) _ hx
  have hm := hq.1.1
  have hj := hq.2.1
  have hM := h.M_pos (.inl ht) hx
  have hh := h.cone.1.2.1.trans (h.negligible.trans (show e^2 ≤ e by rw [sq]; exact mul_le_of_le_one_right h.pos.le h.small))
  have ha := (ScaleLimit.log_near he ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)).2
  have hb := (ScaleLimit.log_near he ((le_add_of_nonneg_left (abs_nonneg _)).trans hh)).2
  have hz : Real.log (quotientJ S e d S.left) =
      Real.log (S.j e d S.left / S.M e d S.left) -
      (S.D.p+1:ℝ)*Real.log (S.m e d S.left / S.M e d S.left) := by
    rw [quotientJ,Real.log_div (by positivity) (by positivity),
      Real.log_mul hj.ne' (pow_ne_zero _ hM.ne'),Real.log_pow,Real.log_pow,
      Real.log_div hj.ne' hM.ne',Real.log_div hm.ne' hM.ne']
    push_cast
    ring
  rw [hz]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ S.D.p + 1)]
  exact (add_le_add hb (mul_le_mul_of_nonneg_left ha (by positivity))).trans_eq (by ring)

def logValue (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  Real.log (S.j e d x * S.M e d x ^ S.D.p / G.level S x ^ (S.D.p+1))

def corrected (G : Graph s) (S : Shot s) (e t : ℝ) :=
  G.logValue S e (S.target e t) (S.D.X t) - (G.I S t + S.D.p*S.D.P.S (S.D.X t))/e

theorem Aligned.log (h : G.Aligned S e d x K) (hu : 0 < u) (hl : u ≤ G.level S x)
    (he : K/u*e ≤ 1/2) (hm : 0 < S.m e d x) (hj : 0 < S.j e d x) (hM : 0 < S.M e d x) :
    |G.logValue S e d x - Real.log (quotientJ S e d x)| ≤ ((S.D.p+1:ℝ)*2*(K/u))*e := by
  have hp := hu.trans_le hl
  have hh : |S.m e d x / G.level S x - 1| ≤ K/u*e := by
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div]
    exact div_le_div₀ ((abs_nonneg _).trans h.1) h.1 hu hl
  have hz : G.logValue S e d x - Real.log (quotientJ S e d x) =
      (S.D.p+1:ℝ)*Real.log (S.m e d x / G.level S x) := by
    rw [logValue,quotientJ,Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_div hm.ne' hp.ne']
    push_cast
    ring
  rw [hz,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ S.D.p + 1)]
  exact (mul_le_mul_of_nonneg_left (ScaleLimit.log_near he hh).2
    (by positivity)).trans_eq (by ring)


namespace Tracked
variable (h : G.Tracked S r T H)
include h

theorem variation (htol : 0 < tol) :
    Small fun e => ∀ t ∈ Icc (0:ℝ) T, G.Variation S e t tol := by
  obtain ⟨C,_,ξ,_,hh⟩ := h.traces
  obtain ⟨u,hu,hm⟩ := h.strip.margin
  obtain ⟨K,hK,ha⟩ := h.aligned
  let B := ((S.D.p+1:ℝ)*2*(K/u)) + (2+(S.D.p+1:ℝ)*2) + (S.D.X T-S.left)
  have ht := half_pos htol
  filter_upwards [hh,h.static.shooting,ha,h.removed_error,
    h.response.choose_spec.uniform h.allShots ht,ScaleLimit.mul_small (K/u)
      (by norm_num : (0:ℝ) < 1/2),ScaleLimit.id_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),ScaleLimit.mul_small B ht]
    with e he hs hv hd hr he' he'' hb t hx
  have hf := he t hx
  have hi := hs.hit hx
  have hy := right_mem_Icc.mpr (h.channel.span hx).le
  have hq := hf.tracks _ (.inl hi) _ hy
  have hj := hq.2.1
  have hM := hf.M_pos (.inl hi) hy
  have h₁ := hf.log_start hi he''.le
  have h₂ := (hv t hx).log hu (hm _ (h.strip.coord hx)).2 he'.le hq.1.1 hj hM
  obtain ⟨h₃,h₄⟩ := hr t hx
  refine ⟨h₃,h₄.trans (half_le_self htol.le),hj,hM,?_⟩
  change |G.corrected S e t - G.L S (G.h S) t| ≤ tol
  have h₅ := hd t hx
  unfold removed at h₅
  unfold corrected
  unfold B at hb
  rw [add_mul,add_mul] at hb
  rw [abs_le] at h₁ h₂ h₄ h₅ ⊢
  constructor <;> linarith only [h₁,h₂,h₄,h₅,hb]

theorem correction_limit (he : NullSeq ε) (hi : ∀ᶠ i in atTop, τ i ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hu : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun i => G.corrected S (ε i) (τ i)) atTop (𝓝 (G.L S (G.h S) t)) := by
  have hl := (h.static.pref.1.2.1 t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,hi⟩)
  have hz : Tendsto (fun i => G.corrected S (ε i) (τ i) - G.L S (G.h S) (τ i))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [he.eventually (h.variation (half_pos hη)),hi] with i hh hx
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (hh _ hx).2.2.2.2 (half_lt_self hη)
  simpa using! hz.add hl

end Tracked
end Graph
end ReturnLaws
