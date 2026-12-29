module

public import Statement
public import Proofs.GaussianBack

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A majorant for the integrated three-jump remainder -/

namespace Gaussian
variable {a b c x y z h : ℝ}

theorem half_scale (x : ℝ) : φ x ≤ φ (x/2) := by
  rw [φ,φ,Real.exp_le_exp]
  nlinarith [sq_nonneg x]

theorem exp_square (x : ℝ) : x^2 * φ x ≤ 2 := by
  rw [φ,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (x^2/2)]

theorem exp_linear (x : ℝ) : (1+|x|)*φ (x/4) ≤ 33 := by
  rw [φ,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp ((x/4)^2/2),sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]

theorem exp_cube (x : ℝ) : (1+|x|)^3 * φ (x/2) ≤ 33^3 * φ (x/4) := by
  have h : φ (x/2) = φ (x/4)^3 * φ (x/4) := by
    rw [φ,φ,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num
    ring
  rw [h,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (by positivity) (pos _).le) (exp_linear x) 3) (pos _).le

theorem product_majorant (x z : ℝ) : φ (x-2*z) * φ x ≤ φ z * φ ((x-2*z)/2) := by
  simp only [φ,← Real.exp_add,Real.exp_le_exp]
  linarith only [sq_nonneg (x-z),sq_nonneg (x-2*z),sq_nonneg x]

theorem offset_phi (hz : 1 ≤ z) : 2*z*φ z ≤ 4 := by
  have h := mul_le_mul_of_nonneg_right
    (show z ≤ z^2 by nlinarith) (pos z).le
  linarith only [exp_square z,h]

def majorK := 1 + 2*N
theorem majorK_one : 1 ≤ majorK := by unfold majorK; linarith [N_pos]
theorem majorK_pos : 0 < majorK := one_pos.trans_le majorK_one

structure Separated (a z : ℝ) : Prop where
  left : a ≤ 0
  center : 1 ≤ z
  rem : 2*z * history a * φ z ≤ 1

namespace Separated
variable (r : Separated a z)
include r

theorem zpos : 0 < z := one_pos.trans_le r.center

theorem main_majorant (hx : a ≤ x) :
    2*z * (φ (x-2*z)*back a x) ≤ majorK * ((1+|x-2*z|)*φ ((x-2*z)/2)) := by
  have hz := r.zpos
  have hn := N_pos
  have hh := history_nonneg r.left
  have h₁ := mul_le_mul_of_nonneg_left (product_majorant x z)
    (show 0 ≤ 2*z*history a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right r.rem (pos ((x-2*z)/2)).le
  have h₃ := mul_le_mul_of_nonneg_left (shifted_back r.left hx
    (show 0 ≤ 2*z by positivity)) (pos (x-2*z)).le
  have h₄ := mul_le_mul_of_nonneg_left (half_scale (x-2*z))
    (show 0 ≤ 2*N*(1+|x-2*z|) by positivity)
  unfold majorK
  linarith only [h₁,h₂,h₃,h₄,mul_nonneg (abs_nonneg (x-2*z)) (pos ((x-2*z)/2)).le]

end Separated

def errorK := 4 * majorK * 33^3 + 8
theorem errorK_pos : 0 < errorK := by unfold errorK; have := majorK_pos; positivity

def excursion (a z x : ℝ) := φ (x-2*z) * back a x
def paired (a z x : ℝ) := φ (x-2*z) * segment a x

def defect (a z x : ℝ) :=
  (4*(x-2*z)^2-2) * excursion a z x - 2 * (φ (x-2*z)*φ x)

def corrector (a z x : ℝ) :=
  (2*z - 2*(x-2*z)) * excursion a z x - 2 * paired a z x

theorem cexcursion (a z : ℝ) : Continuous (excursion a z) :=
  (cont.comp (continuous_id.sub continuous_const)).mul (cback a)
theorem cpaired (a z : ℝ) : Continuous (paired a z) :=
  (cont.comp (continuous_id.sub continuous_const)).mul (csegment a)
theorem cdefect (a z : ℝ) : Continuous (defect a z) := by
  exact (Continuous.mul (by fun_prop) (cexcursion a z)).sub
    (continuous_const.mul ((cont.comp (continuous_id.sub continuous_const)).mul cont))

theorem excursion_nonneg (hx : a ≤ x) (z : ℝ) : 0 ≤ excursion a z x :=
  mul_nonneg (pos _).le (back_nonneg hx)
theorem paired_nonneg (hx : a ≤ x) (z : ℝ) : 0 ≤ paired a z x :=
  mul_nonneg (pos _).le (segment_nonneg hx)

theorem exp_square_major {p q : ℝ}
    (hq : p ≤ majorK * ((1+|q|)*φ (q/2))) :
    4*(1+|q|)^2 * p ≤ 4 * majorK * 33^3 * φ (q/4) := by
  apply (mul_le_mul_of_nonneg_left hq (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (exp_cube q) majorK_pos.le]

theorem Separated.defect_bound (r : Separated a z) (hx : a ≤ x) :
    2*z*|defect a z x| ≤ errorK * φ ((x-2*z)/4) := by
  have hz := r.zpos
  let q := x-2*z
  have hp := pos q
  have h₀ : |4*q^2-2| ≤ 4*(1+|q|)^2 := by
    exact abs_le.mpr ⟨by linarith only [sq_nonneg q,sq_abs q,abs_nonneg q],
      by linarith only [sq_abs q,abs_nonneg q]⟩
  have h₁ : 2*z*|(4*q^2-2) * excursion a z x| ≤ 4*majorK*33^3 * φ (q/4) := by
    rw [abs_mul,abs_of_nonneg (excursion_nonneg hx z),mul_left_comm]
    have hnn := mul_nonneg (show 0 ≤ 2*z by positivity) (excursion_nonneg hx z)
    exact (mul_le_mul_of_nonneg_right h₀ hnn).trans (exp_square_major (r.main_majorant hx))
  have h₂ : 2*z*|2 * (φ q*φ x)| ≤ 8 * φ (q/4) := by
    have := pos x
    rw [abs_of_pos (by positivity)]
    have h := mul_le_mul_of_nonneg_left (product_majorant x z) (show 0 ≤ 2*z by positivity)
    have h' := mul_le_mul_of_nonneg_right (offset_phi r.center) (pos (q/2)).le
    have hm : φ (q/2) ≤ φ (q/4) := by
      simpa only [div_div,show (2:ℝ)*2=4 by norm_num] using half_scale (q/2)
    unfold q at *
    linarith only [h,h',hm]
  rw [defect,errorK,add_mul]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans
  rw [mul_add]
  exact add_le_add h₁ h₂

theorem Separated.endpoint_bound (r : Separated a z) (hx : 2*z ≤ x-2*z) :
    2*z*|corrector a z x| ≤ 4 * majorK * 33^3 + 4*N := by
  have hz := r.zpos
  have ha : a ≤ x := by linarith [r.left]
  let q := x-2*z
  have hq : 2*z ≤ q := hx
  have hq₁ : 1 ≤ q := by linarith [r.center]
  have hq₀ : 0 ≤ q := zero_le_one.trans hq₁
  have hh : |2*z - 2*q| ≤ 4*(1+|q|)^2 := by
    rw [abs_of_nonpos (by linarith),abs_of_nonneg hq₀]
    linarith [sq_nonneg q]
  have hp := mul_nonneg (show 0 ≤ 2*z by positivity) (excursion_nonneg ha z)
  have h₁ : 2*z * |(2*z - 2*q)*excursion a z x| ≤ 4*majorK*33^3 := by
    rw [abs_mul,abs_of_nonneg (excursion_nonneg ha z),mul_left_comm]
    apply (mul_le_mul_of_nonneg_right hh hp).trans
    exact (exp_square_major (r.main_majorant ha)).trans
      (mul_le_of_le_one_right (by have := majorK_pos; positivity) (le_one _))
  have h₂ : 2*z*|2*paired a z x| ≤ 4*N := by
    have hn := N_pos
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (paired_nonneg ha z)),paired]
    have hg : 2*z*φ q ≤ 2 := le_trans (mul_le_mul_of_nonneg_right
      (hq.trans (by nlinarith : q ≤ q^2)) (pos _).le) (exp_square q)
    have hb := mul_le_mul hg (segment_bound a x) (segment_nonneg ha) (by norm_num)
    unfold q at hb
    linarith only [hb]
  rw [corrector]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans
  rw [mul_add]
  exact add_le_add h₁ h₂

theorem corrector_deriv (a z x : ℝ) :
    HasDerivAt (corrector a z)
      (2*z*paired a z x - (2*z)^2*excursion a z x + defect a z x) x := by
  have hg := (deriv (x-2*z)).comp x ((hasDerivAt_id' x).sub_const (2*z))
  have he := hg.fun_mul (back_deriv a x)
  have hp := hg.fun_mul (segment_deriv a x)
  have ht := (((hasDerivAt_id' x).sub_const (2*z)).const_mul 2).const_sub (2*z)
  convert (ht.fun_mul he).fun_sub (hp.const_mul 2) using 1
  · rfl
  simp only [defect,excursion,paired,Function.comp_apply]
  ring


theorem integrated_corrector (a b z : ℝ) :
    corrector a z b =
      2*z*(∫ x in a..b, paired a z x) - (2*z)^2*(∫ x in a..b, excursion a z x)
        + ∫ x in a..b, defect a z x := by
  have h₀ : IntervalIntegrable (fun x => 2*z * paired a z x) volume a b :=
    (continuous_const.mul (cpaired _ _)).intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun x => (2*z)^2 * excursion a z x) volume a b :=
    (continuous_const.mul (cexcursion _ _)).intervalIntegrable _ _
  have h₂ := (cdefect a z).intervalIntegrable (μ := volume) a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => corrector_deriv a z x) ((h₀.sub h₁).add h₂)
  rw [intervalIntegral.integral_add (h₀.sub h₁) h₂,intervalIntegral.integral_sub h₀ h₁,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    show corrector a z a = 0 by simp [corrector,excursion,paired],sub_zero] at h
  exact h.symm

theorem Separated.integrated_error (r : Separated a z) (hab : a ≤ b) :
    2*z*|(∫ x in a..b, defect a z x)| ≤ errorK*(4*N) := by
  have hz := r.zpos
  have h := intervalIntegral.abs_integral_le_integral_abs (f := defect a z) (μ := volume) hab
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← intervalIntegral.integral_const_mul]
  have hc : Continuous (fun x => errorK * φ ((x-2*z)/4)) :=
    continuous_const.mul (cont.comp (by fun_prop : Continuous (fun x => (x-2*z)/4)))
  apply (intervalIntegral.integral_mono_on hab
    ((continuous_const.mul (cdefect a z).abs).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (fun _ hx => r.defect_bound hx.1)).trans
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => φ (x/4)) (2*z),
    intervalIntegral.integral_comp_div φ (by norm_num : (4:ℝ) ≠ 0),
    smul_eq_mul,← G_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (G_pos _)).trans (G_le _)) (by norm_num)) errorK_pos.le

end Gaussian
end ReturnLaws
