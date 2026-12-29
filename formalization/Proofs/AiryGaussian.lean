module

public import Statement
public import Proofs.AiryRay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Branches of the complex half Gaussian -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

/-- On the right half plane the principal square root of the square
returns the original number. This fixes the sign of each Gaussian. -/
theorem half_square (hp : 0 < z.re) : (z^2) ^ (1/2:ℂ) = z := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have he : (log z * 2).im = 2 * z.arg := by simp [mul_two,two_mul,log_im]
  rw [← cpow_two,← cpow_mul _ (by rw [he]; linarith) (by rw [he]; linarith),
    show (2:ℂ)*(1/2) = 1 by norm_num,cpow_one]

/-- R is the signed square root of -1/c along the outgoing direction d. -/
structure Saddle (c d R : ℂ) : Prop where
  sector : Sector d
  fall : (c*d^2).re < 0
  square : c*R^2 = -1
  branch : 0 < (R/d).re

variable {R : ℂ}

namespace Saddle
variable (hs : Saddle c d R)
include hs

theorem nonzero : d ≠ 0 := by
  have hv := hs.sector
  intro he
  simp [Sector,he] at hv

theorem center : c ≠ 0 := by
  intro he
  have hv := hs.square
  simp [he] at hv

theorem width : 0 < (-(c*d^2)).re := by
  rw [neg_re]; exact neg_pos.mpr hs.fall

theorem gaussian :
    d * (∫ t : ℝ in Ioi 0, exp (c*d^2*(t:ℂ)^2)) = (Real.sqrt π:ℂ) * R / 2 := by
  have ha := hs.nonzero
  have hb := hs.center
  have hg := integral_gaussian_complex_Ioi hs.width
  simp only [neg_neg] at hg
  have hx : ((Real.sqrt π:ℂ)*(R/d))^2 = π / -(c*d^2) := by
    rw [mul_pow,← ofReal_pow,Real.sq_sqrt Real.pi_pos.le,div_pow]
    field_simp
    linear_combination hs.square
  have hy : 0 < ((Real.sqrt π:ℂ)*(R/d)).re := by
    rw [re_ofReal_mul]
    exact mul_pos (Real.sqrt_pos.2 Real.pi_pos) hs.branch
  rw [hg,← hx,half_square hy]
  field_simp

end Saddle

end Airy
end ReturnLaws
