module

public import Statement
public import Proofs.PoleLog
public import Proofs.TurningComplex

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Boundary values of the primitive and the signed phase difference -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

open Complex Turning

theorem primitive_re (hg : res g ≠ 0) (hx : 0 < x) :
    (primitive g (-res g / upper x)).re = logWeight g + Real.log x / 4 := by
  rw [upper_positive hx.le]
  simp only [primitive,logWeight,sub_re,Complex.re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,log_re,
    Complex.div_ofNat_re,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hx),norm_mul,norm_I,one_mul]
  rw [Real.log_div (norm_ne_zero_iff.mpr hg) (Real.sqrt_pos.mpr hx).ne',Real.log_sqrt hx.le]
  ring

theorem primitive_im (hR : 0 < z.re) (hI : z.im = 0)
    (he : ∀ i, (g i).im = 0) (hn : (g j).re < 0)
    (hp : ∀ i, i ≠ j → 0 < (g i).re) :
    (primitive g z).im = (∑ i : Fin k, xi i * (-(Real.pi/2))) + xi j * Real.pi := by
  have ha (i : Fin k) : xi i * arg (-I * g i) =
      xi i * (-(Real.pi/2)) + if i = j then xi j * Real.pi else 0 := by
    by_cases hi : i = j
    · subst i
      have h : arg (-I*g j) = Real.pi/2 := arg_eq_pi_div_two_iff.mpr (by simp [he,hn])
      rw [h,ite_eq_left rfl]; ring
    have h : arg (-I*g i) = -(Real.pi/2) := arg_eq_neg_pi_div_two_iff.mpr (by simp [he,hp i hi])
    rw [h,ite_eq_right hi,add_zero]
  simp only [primitive,sub_im,Complex.im_sum,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,log_im,Complex.div_ofNat_im,
    arg_eq_zero_iff.mpr ⟨hR.le,hI⟩,zero_div,sub_zero,ha,Finset.sum_add_distrib]
  simp

theorem endpoint_shift (hl : lo.val = 0) (hh : hi.val+1 = k) :
    xi hi * Real.pi - xi lo * Real.pi = Real.pi * (1 - 1/(k:ℝ)) := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (hi.val:ℝ) + 1 = k := by exact_mod_cast hh
  unfold xi
  rw [hl,Nat.cast_zero]
  field_simp
  linear_combination 2 * he

end Pole
end ReturnLaws
