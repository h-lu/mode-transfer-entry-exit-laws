module

public import Statement
public import Proofs.AiryPaths
public import Proofs.AiryGaussian

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The growing, recessive and oscillatory Gaussian branches -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

def quarter : ℂ := exp (↑(π/4:ℝ)*I)

theorem quarter_sq : quarter^2 = I := by
  rw [quarter,sq,← exp_add]
  apply Eq.trans _ exp_pi_div_two_mul_I
  push_cast
  congr 1
  ring

theorem plus_left : Saddle (-1) leftDir (-1) := by
  refine ⟨left_sector,?_,?_,?_⟩ <;>
    norm_num [leftDir,pow_two,div_re,normSq_apply]

theorem plus_right : Saddle (-1) rightDir 1 := by
  refine ⟨right_sector,?_,?_,?_⟩ <;>
    norm_num [rightDir,pow_two,div_re,normSq_apply]

theorem minus_left : Saddle 1 (conj upDir) (-I) := by
  constructor <;> norm_num [sector_iff,upDir,pow_two,div_re,normSq_apply]

theorem minus_right : Saddle 1 upDir I := by
  constructor <;> norm_num [sector_iff,upDir,pow_two,div_re,normSq_apply]

theorem osc_left : Saddle I leftDir (-quarter) := by
  refine ⟨left_sector,?_,?_,?_⟩
  · norm_num [leftDir,pow_two]
  · rw [neg_sq,quarter_sq,I_mul_I]
  rw [quarter,exp_ofReal_mul_I]
  norm_num [leftDir,Real.cos_pi_div_four,Real.sin_pi_div_four,
    div_re,normSq_apply]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]

theorem osc_right : Saddle I rightDir quarter := by
  refine ⟨right_sector,?_,?_,?_⟩
  · norm_num [rightDir,pow_two]
  · rw [quarter_sq,I_mul_I]
  rw [quarter,exp_ofReal_mul_I]
  norm_num [rightDir,Real.cos_pi_div_four,Real.sin_pi_div_four,
    div_re,normSq_apply]
  positivity

end Airy
end ReturnLaws
