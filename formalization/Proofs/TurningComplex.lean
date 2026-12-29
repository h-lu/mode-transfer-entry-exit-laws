module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The continuous upper determination of the square root on the real axis -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

def upper (x : ℝ) : ℂ := (Real.sqrt x:ℂ) + (Real.sqrt (-x):ℂ)*Complex.I

@[simp] theorem upper_re (x : ℝ) : (upper x).re = Real.sqrt x := by simp [upper]
@[simp] theorem upper_im (x : ℝ) : (upper x).im = Real.sqrt (-x) := by simp [upper]

theorem upper_positive (hx : 0 ≤ x) : upper x = (Real.sqrt x:ℂ) := by
  simp [upper,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx)]

theorem upper_negative (hx : x ≤ 0) : upper x = (Real.sqrt (-x):ℂ)*Complex.I := by
  simp [upper,Real.sqrt_eq_zero_of_nonpos hx]

theorem upper_sq (x : ℝ) : upper x ^ 2 = (x:ℂ) := by
  rcases le_total 0 x with h|h
  · rw [upper_positive h,← Complex.ofReal_pow,Real.sq_sqrt h]
  rw [upper_negative h,mul_pow,Complex.I_sq,← Complex.ofReal_pow,
    Real.sq_sqrt (neg_nonneg.mpr h),Complex.ofReal_neg]; ring

theorem upper_ne (h : x ≠ 0) : upper x ≠ 0 := by
  intro he
  exact h (Complex.ofReal_eq_zero.mp (by rw [← upper_sq,he]; simp))

theorem upper_cont : Continuous upper := by unfold upper; fun_prop

theorem upper_sum (x y : ℝ) : Real.sqrt |y| ≤ ‖upper x + upper y‖ := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,upper_re,upper_re]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  rw [abs_of_nonpos h]
  apply le_trans _ (Complex.im_le_norm _)
  rw [Complex.add_im,upper_im,upper_im]
  exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

theorem upper_lip (x : ℝ) (hy : y ≠ 0) :
    ‖upper x - upper y‖ ≤ |x-y| * (Real.sqrt |y|)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr (abs_pos.mpr hy))]
  apply (mul_le_mul_of_nonneg_left (upper_sum x y) (norm_nonneg _)).trans
  rw [← norm_mul,mul_comm,← sq_sub_sq,upper_sq,upper_sq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem upper_deriv {f : ℝ → ℝ} (hd : HasDerivAt f y t) (hn : f t ≠ 0) :
    HasDerivAt (fun u => upper (f u)) ((y:ℂ)/(2*upper (f t))) t := by
  have h := ((hd.sqrt hn).ofReal_comp.add
    ((hd.neg.sqrt (neg_ne_zero.mpr hn)).ofReal_comp.mul_const Complex.I))
  have hu : DifferentiableAt ℝ (fun u => upper (f u)) t := h.differentiableAt
  apply hu.hasDerivAt.congr_deriv
  have hv := hu.hasDerivAt.pow 2
  rw [show (fun u => upper (f u))^2 = (fun u => (f u : ℂ)) from funext fun _ => upper_sq _] at hv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hv
  rw [eq_div_iff (mul_ne_zero two_ne_zero (upper_ne hn)),mul_comm]
  exact hv.unique hd.ofReal_comp

end Turning
end ReturnLaws
