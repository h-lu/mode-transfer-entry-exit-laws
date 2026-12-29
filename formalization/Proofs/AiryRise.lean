module

public import Statement
public import Proofs.AiryScaled
public import Proofs.AiryMean

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Action primitive, including differentiation at the simple zero -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

theorem rise_nonpos (hx : x ≤ 0) : rise x = 0 := by
  rcases hx.eq_or_lt with rfl|h
  · exact rise_zero
  rw [rise,ite_eq_right h.not_ge]

theorem rise_nonneg (hx : 0 ≤ x) : rise x = (2/3)*x^(3/2:ℝ) := by
  have hh : (fourth x ^ 4)^(3/2:ℝ) = fourth x^6 := by
    rw [← Real.rpow_natCast_mul (fourth_nonneg x)]
    norm_num
  rw [fourth_pow,abs_of_nonneg hx] at hh
  rw [rise,ite_eq_left hx,hh,arc]
  ring

theorem rise_deriv (x : ℝ) : HasDerivAt rise (Real.sqrt (max x 0)) x := by
  have hp (hx : 0 ≤ x) : HasDerivWithinAt rise (Real.sqrt (max x 0)) (Ici 0) x := by
    apply (((Side.kernel_dx x).const_mul (2/3)).hasDerivWithinAt (s := Ici 0)).congr
      (f₁ := rise) (fun _ hy => rise_nonneg hy) (rise_nonneg hx) |>.congr_deriv
    rw [max_eq_left hx,Real.sqrt_eq_rpow,Side.kernel]
    ring
  have hn (hx : x ≤ 0) : HasDerivWithinAt rise (Real.sqrt (max x 0)) (Iic 0) x := by
    rw [max_eq_right hx,Real.sqrt_zero]
    exact (hasDerivWithinAt_const x (Iic (0:ℝ)) 0).congr
      (fun _ hy => rise_nonpos hy) (rise_nonpos hx)
  rcases lt_trichotomy x 0 with h|h|h
  · exact (hn h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hn h.le).union (hp h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  exact (hp h.le).hasDerivAt (Ici_mem_nhds h)

theorem rise_ge (x : ℝ) : 0 ≤ rise x := by
  rcases le_total 0 x with hx|hx
  · rw [rise_nonneg hx]; positivity
  exact (rise_nonpos hx).ge

theorem lift_root (x y : ℝ) :
    Real.sqrt (max (x^4*y) 0) = x^2 * Real.sqrt (max y 0) := by
  rw [show max (x^4*y) 0 = x^4 * max y 0 by rw [mul_max_of_nonneg _ _ (by positivity),mul_zero],
    Real.sqrt_mul (by positivity),show x^4 = (x^2)^2 by ring,Real.sqrt_sq (sq_nonneg x)]

end Airy
end ReturnLaws
