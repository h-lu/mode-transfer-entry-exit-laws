module

public import Statement
public import Proofs.AiryScaled

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Endpoint profiles on both sides of a turning point -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex
theorem amp_pos (n : ℕ) (hr : 0 < r) : 0 < amp n r := by unfold amp; positivity

theorem amp_combine (n : ℕ) (hh : 0 < h) (r : ℝ) :
    amp n h * amp n (r/h) = amp n r := by
  unfold amp
  rw [div_mul_div_comm,← mul_pow,← mul_pow,mul_div_cancel₀ _ hh.ne']

theorem positive_scale (hn : n ≤ 1) (hh : 0 < h) (hr : 0 < r) :
    colA n h (r^4) = amp n r * recess n (r/h) ∧
    colB n h (r^4) = amp n r * grow n (r/h) := by
  have hv := div_pos hr hh
  rw [colA,colB,aNorm,bNorm,← div_pow,rise_four hv.le,
    bi_scale hn hv,ai_scale hn hv,← amp_combine n hh r,Real.exp_neg]
  have he := Real.exp_pos (arc (r/h))
  constructor <;> field_simp

theorem negative_scale (hn : n ≤ 1) (hh : 0 < h) (hr : 0 < r) :
    colA n h (-r^4) = amp n r * (oscillate n (r/h)).im ∧
    colB n h (-r^4) = amp n r * (oscillate n (r/h)).re := by
  have hv := div_pos hr hh
  rw [colA,colB,aNorm,bNorm,neg_div,← div_pow,rise_neg_four,
    (osc_scale hn hv).1,(osc_scale hn hv).2,← amp_combine n hh r]
  simp only [neg_zero,Real.exp_zero,one_mul,mul_assoc,and_self]

/-- All endpoint profiles have leading terms bounded by one. -/
def leadA (n : ℕ) (z w : ℝ) :=
  if 0 ≤ z then (-1:ℝ)^n/2 else ((-I)^n * unitPhase w).im

def leadB (n : ℕ) (z w : ℝ) :=
  if 0 ≤ z then 1 else ((-I)^n * unitPhase w).re

theorem leads (n : ℕ) (z w : ℝ) : |leadA n z w| ≤ 1 ∧ |leadB n z w| ≤ 1 := by
  have ht : ‖(-I)^n * unitPhase w‖ = 1 := by
    rw [unitPhase,norm_mul,norm_exp_ofReal_mul_I,norm_pow,norm_neg,norm_I,one_pow,one_mul]
  unfold leadA leadB
  split
  · norm_num [abs_div,abs_pow]
  exact ⟨(abs_im_le_norm _).trans_eq ht,(abs_re_le_norm _).trans_eq ht⟩

theorem osc_parts (n : ℕ) (hr : 0 < r) :
    |(oscillate n r).im - ((-I)^n * unitPhase r).im| ≤ oscCost n / r^6 ∧
    |(oscillate n r).re - ((-I)^n * unitPhase r).re| ≤ oscCost n / r^6 := by
  rw [← sub_im,← sub_re]
  exact ⟨(abs_im_le_norm _).trans (osc_close n hr),(abs_re_le_norm _).trans (osc_close n hr)⟩

end Airy
end ReturnLaws
