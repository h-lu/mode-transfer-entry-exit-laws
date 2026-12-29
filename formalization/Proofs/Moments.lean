module

public import Statement
public import Proofs.Planes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Gaussian moments of a complex crossing -/

namespace Oscillation
open Complex
variable {c M ξ L : ℝ} {D : Oscillation}

def bell (c t : ℝ) := Real.exp (-(c/2)*t^2)

def mass (c : ℝ) (j : ℕ) := ∫ t, |t|^j * bell c t

theorem bell_pos (c t : ℝ) : 0 < bell c t := Real.exp_pos _

theorem bell_integrable (hc : 0 < c) (j : ℕ) :
    Integrable (fun t => |t|^j * bell c t) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (half_pos hc)
    (s := j) (by linarith [Nat.cast_nonneg (α := ℝ) j])).norm
  simpa [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,bell,abs_of_pos] using h

theorem mass_nonneg (c : ℝ) (j : ℕ) : 0 ≤ mass c j :=
  integral_nonneg (fun t => mul_nonneg (by positivity) (bell_pos c t).le)

def phase (z : ℂ) (ξ t : ℝ) := I * ξ * t - z * (t : ℂ)^2 / 2

theorem phase_re (z : ℂ) (ξ t : ℝ) : (phase z ξ t).re = -(z.re/2)*t^2 := by
  simp [phase,div_eq_mul_inv,pow_two]
  ring

theorem moment_bound (h : c ≤ (deriv D.g 0).re) (ξ : ℝ) (j : ℕ) (t : ℝ) :
    ‖D.momentFn ξ j t‖ ≤ |t|^j * bell c t := by
  change ‖(t : ℂ)^j * exp (phase (deriv D.g 0) ξ t)‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_exp,phase_re]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (by linarith)) (sq_nonneg _))) (by positivity)

theorem moment_integrable (hc : 0 < c) (h : c ≤ (deriv D.g 0).re) (ξ : ℝ) (j : ℕ) :
    Integrable (D.momentFn ξ j) :=
  (bell_integrable hc j).mono' (Continuous.aestronglyMeasurable (by unfold momentFn; fun_prop))
    (ae_of_all _ (moment_bound h ξ j))

theorem moment_le (hc : 0 < c) (h : c ≤ (deriv D.g 0).re) (ξ : ℝ) (j : ℕ) :
    ‖D.moment ξ j‖ ≤ mass c j :=
  norm_integral_le_of_norm_le (bell_integrable hc j) (ae_of_all _ (moment_bound h ξ j))


theorem gaussianRoot_pos (h : 0 < (deriv D.g 0).re) : 0 < D.gaussianRoot.re := by
  set z := deriv D.g 0
  let w := 2*(Real.pi : ℂ)/z
  have hz : z ≠ 0 := by intro H; simp [H] at h
  have hw : 0 < w.re := by
    simp [w,div_eq_mul_inv,inv_re]
    exact mul_pos (by positivity) (div_pos h (normSq_pos.mpr hz))
  have hp := arg_lt_pi_iff.mpr (Or.inl hw.le)
  change 0 < (exp (log w / 2)).re
  rw [exp_re]
  apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
  rw [show (log w / 2).im = w.arg/2 by rw [← ofReal_ofNat,div_ofReal_im,log_im]]
  constructor <;> linarith [neg_pi_lt_arg w]

theorem moment_zero (h : 0 < (deriv D.g 0).re) (ξ : ℝ) :
    D.moment ξ 0 =
      D.gaussianRoot * exp (-((ξ : ℂ)^2)/(2*deriv D.g 0)) := by
  set z := deriv D.g 0
  have hz : z ≠ 0 := by intro H; simp [H] at h
  have hp : (-z/2).re < 0 := by simp [div_eq_mul_inv]; linarith
  have he : D.moment ξ 0 = ∫ t : ℝ, exp ((-z/2)*(t:ℂ)^2 + I*ξ*t + 0) := by
    unfold moment
    congr 1
    funext t
    simp only [momentFn,pow_zero,one_mul,z]
    congr 1
    ring
  rw [he,integral_cexp_quadratic hp,cpow_def_of_ne_zero (by
    exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (neg_ne_zero.mpr
      (div_ne_zero (neg_ne_zero.mpr hz) two_ne_zero)))]
  change _ = exp (log (2*Real.pi/z)/2) * exp _
  rw [show (Real.pi : ℂ) / -(-z / 2) = 2*Real.pi/z by field_simp,
    mul_one_div,mul_pow,I_sq]
  congr 2
  field_simp
  ring


/-- A uniform positive lower bound for the leading moment in a bounded
scaled frequency window. -/
def floorMoment (M c L : ℝ) := Real.exp (Real.log (2*Real.pi/(2*M))/2 - L^2/(2*c))

theorem floorMoment_pos (M c L : ℝ) : 0 < floorMoment M c L := Real.exp_pos _

theorem moment_lower (hc : 0 < c) (h : c ≤ (deriv D.g 0).re)
    (hz : ‖deriv D.g 0‖ ≤ 2*M) (hξ : |ξ| ≤ L) :
    floorMoment M c L ≤ ‖D.moment ξ 0‖ := by
  have hc' := h.trans (re_le_norm _)
  have hp := hc.trans_le hc'
  have hM := hp.trans_le hz
  rw [moment_zero (hc.trans_le h),norm_mul,gaussianRoot,norm_exp,norm_exp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← ofReal_ofNat (n := 2),div_ofReal_re,log_re,norm_div,norm_mul,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [ofReal_ofNat]
  have hl : Real.log (2*Real.pi/(2*M)) ≤ Real.log (2*Real.pi/‖deriv D.g 0‖) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hp hz)
  have hr : ‖-((ξ : ℂ)^2)/(2*deriv D.g 0)‖ ≤ L^2/(2*c) := by
    rw [norm_div,norm_neg,norm_pow,norm_mul,norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    gcongr
  have hx := neg_le_abs ((-((ξ : ℂ)^2)/(2*deriv D.g 0)).re)
  have hy := abs_re_le_norm (-((ξ : ℂ)^2)/(2*deriv D.g 0))
  linarith


end Oscillation
end ReturnLaws
