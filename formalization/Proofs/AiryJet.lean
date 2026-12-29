module

public import Statement
public import Proofs.AiryMoments
public import Proofs.ExpRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Gaussian errors with cubic damping on each saddle ray -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex
def shift (g : ℂ) (h t : ℝ) := g * (h:ℂ) * (t:ℂ)^3
def jet (c g : ℂ) (n : ℕ) (h t : ℝ) := base c n t * exp (shift g h t)
def profile (c g : ℂ) (n : ℕ) (h : ℝ) := ∫ t : ℝ in Ioi 0, jet c g n h t

theorem shift_re (hg : g.re ≤ 0) (hh : 0 ≤ h) (ht : 0 ≤ t) : (shift g h t).re ≤ 0 := by
  rw [shift,← ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hg hh) (by positivity)

theorem shift_norm (g : ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖shift g h t‖ = ‖g‖*h*t^3 := by
  simp only [shift,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hh]

theorem jet_int (hc : 0 < c.re) (hg : g.re ≤ 0) (n : ℕ) (hh : 0 ≤ h) :
    IntegrableOn (jet c g n h) (Ioi (0:ℝ)) := by
  have hi : Continuous (jet c g n h) := by unfold jet base shift; fun_prop
  apply Integrable.mono (base_int hc n) hi.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [jet,norm_mul,norm_exp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (shift_re hg hh (le_of_lt ht)))

theorem jet_one (c : ℂ) (hg : g.re ≤ 0) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖jet c g 1 h t - base c 1 t‖ ≤ ‖g‖*h * density c 4 t := by
  rw [jet,← mul_sub_one,norm_mul,base_norm _ _ ht]
  have hv := exp_difference (shift_re hg hh ht) (show (0:ℂ).re ≤ 0 from le_rfl)
  rw [exp_zero,sub_zero,Real.exp_zero,mul_one,shift_norm _ hh ht] at hv
  refine (mul_le_mul_of_nonneg_left hv (by unfold density; positivity :
    0 ≤ density c 1 t)).trans_eq ?_
  unfold density
  ring

theorem jet_zero (c : ℂ) (hg : g.re ≤ 0) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖jet c g 0 h t - base c 0 t - (g*(h:ℂ)) * base c 3 t‖ ≤
      (‖g‖*h)^2 * density c 6 t := by
  have hv := exp_error (shift_re hg hh ht) (show (0:ℂ).re ≤ 0 from le_rfl)
  rw [exp_zero,sub_zero,mul_one,Real.exp_zero,mul_one,shift_norm _ hh ht] at hv
  rw [show jet c g 0 h t - base c 0 t - (g*(h:ℂ)) * base c 3 t =
      base c 0 t * (exp (shift g h t)-1-shift g h t) by unfold jet base shift; ring,
    norm_mul,base_norm _ _ ht]
  refine (mul_le_mul_of_nonneg_left hv (by unfold density; positivity :
    0 ≤ density c 0 t)).trans_eq ?_
  unfold density
  ring

end Airy
end ReturnLaws
