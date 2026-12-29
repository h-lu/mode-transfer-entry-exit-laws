module

public import Statement
public import Proofs.WeightedVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A weighted Volterra estimate with an integrable squared envelope -/

set_option synthInstance.maxHeartbeats 180000
namespace Propagator
variable {n : ℕ} {A B : ℝ → Op n} {e a b c x y t s r C D K L M R H : ℝ}
  {g w : ℝ → ℝ}

/-- A weighted evolution bound for every forward subinterval, and an
integrable squared weight. Here D bounds the full generator discrepancy. -/
structure Comparison (A B : ℝ → Op n) (g w : ℝ → ℝ) (e a b C D H : ℝ) : Prop where
  target : ContinuousOn A (Icc a b)
  model : ContinuousOn B (Icc a b)
  rate : ContinuousOn g (Icc a b)
  weight : ContinuousOn w (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 < w t
  cap : 0 < C
  size : 0 ≤ D
  total : 0 ≤ H
  kernel : OnPairs a b fun s t => ‖normEvol B g e t s‖ ≤ C*w t*w s
  residual : ∀ t ∈ Icc a b, ‖(1/e) • (A t - B t)‖ ≤ D
  mass : OnPairs a b fun s t => (∫ r in s..t, (w r)^2) ≤ H

namespace Comparison
variable (h : Comparison A B g w e a b C D H)
include h

theorem step (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hK : 0 ≤ K) (hv : ∀ r ∈ Icc s t, ‖normEvol A g e r s‖ ≤ K*w r) :
    ‖normEvol A g e t s - normEvol B g e t s‖ ≤ C*D*H*K*w t := by
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  have hc := h.cap
  have hd := h.size
  have hp := h.pos _ ht'
  let L := C*D*K*w t
  have hL : 0 ≤ L := by unfold L; positivity
  rw [variation h.target h.model h.rate e hs ht']
  have hu : ContinuousOn (fun r => L*w r^2) (Icc s t) :=
    continuousOn_const.mul ((h.weight.mono (Icc_subset_Icc hs.1 ht.2)).pow 2)
  have hi := (hu.intervalIntegrable_of_Icc (μ := volume) ht.1).1
  rw [intervalIntegral.integral_of_le ht.1]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1.le,hr.2.trans ht.2⟩
    have hy := h.pos r hr'
    have hh := (norm_mul_le _ _).trans (mul_le_mul (h.kernel r hr' t ⟨hr.2,ht.2⟩)
      (h.residual r hr') (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans ((mul_le_mul hh (hv r ⟨hr.1.le,hr.2⟩)
      (norm_nonneg _) (by positivity)).trans_eq (by unfold L; ring))
  rw [← intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.mass s hs t ht) hL).trans_eq (by unfold L; ring)

end Comparison

end Propagator
end ReturnLaws
