module

public import Statement
public import Proofs.FrequencyGauge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Weights on the real interval for the smooth perturbation -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}

def f (z : ℂ) := z^2/2-I*z
def weight (e t : ℝ) := exp (-f t / e)
def transfer (e : ℝ) (Y : ℝ → Planes) (t : ℝ) := weight e t * Y t 1

theorem weight_deriv (e t : ℝ) :
    HasDerivAt (weight e) (weight e t * (-(t-I)/e)) t := by
  have ht : HasDerivAt (fun t : ℝ => f t) (t-I) t := by
    have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by simpa using (hasDerivAt_id' t).ofReal_comp
    convert ((h.fun_pow 2).div_const 2).fun_sub (h.const_mul I) using 1
    · rfl
    norm_num
  exact (ht.neg.div_const (e:ℂ)).cexp

theorem weight_cont (e : ℝ) : Continuous (weight e) :=
  continuous_iff_continuousAt.mpr fun t => (weight_deriv e t).continuousAt

theorem weight_norm (he : 0 < e) (x : ℝ) :
    ‖weight e x‖ = φ (x / Real.sqrt e) := by
  rw [weight,norm_exp,φ,div_pow,Real.sq_sqrt he.le,div_ofReal_re,neg_re]
  congr 1
  simp [f,pow_two]
  ring

theorem weight_le (he : 0 < e) (ht : t ≤ x) (hx : x ≤ 0) :
    ‖weight e t‖ ≤ φ ((t-x)/Real.sqrt e)*‖weight e x‖ := by
  rw [weight_norm he,weight_norm he,φ,φ,φ,← Real.exp_add,Real.exp_le_exp]
  simp only [div_pow,Real.sq_sqrt he.le]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (neg_nonneg.mpr hx)]

theorem weight_ge (he : 0 < e) (ht : 0 ≤ t) (hx : t ≤ x) :
    ‖weight e x‖ ≤ φ ((t-x)/Real.sqrt e)*‖weight e t‖ := by
  rw [weight_norm he,weight_norm he,φ,φ,φ,← Real.exp_add,Real.exp_le_exp]
  simp only [div_pow,Real.sq_sqrt he.le]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) ht]

theorem mass (he : 0 < e) (s x t : ℝ) :
    (∫ y in s..x, φ ((y-t)/Real.sqrt e)) ≤ Real.sqrt e * N := by
  have hr := Real.sqrt_pos.mpr he
  rw [intervalIntegral.integral_comp_sub_right (fun y => φ (y/Real.sqrt e)),
    intervalIntegral.integral_comp_div φ hr.ne',← G_sub,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (G_pos _)).trans (G_le _)) hr.le

theorem weight_mass (he : 0 < e) (s x : ℝ) :
    (∫ y in s..x, ‖weight e y‖) ≤ Real.sqrt e * N := by
  simp_rw [weight_norm he]
  simpa only [sub_zero] using mass he s x 0

theorem envelope (he : 0 < e) (x : ℝ) :
    ‖weight e x‖ * x^2 ≤ 2*e := by
  rw [weight_norm he,φ,div_pow,Real.sq_sqrt he.le,neg_div,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (x^2/e/2)
  field_simp at h
  rw [div_div]
  linarith

structure Estimate (D : Oscillator) (e M : ℝ) (Y : ℝ → Planes) : Prop extends RootRegime e where
  bound : D.Slice M
  size : 0 < M
  line : D.OnLine (1/e) (1/e) Y
  smallness : 10*M^2*N*Real.sqrt e ≤ 1

theorem left_sub : Jl ⊆ J := Icc_subset_Icc_right (by norm_num)
theorem right_sub : Jr ⊆ J := Icc_subset_Icc_left (by norm_num)
theorem zero_left : (0:ℝ) ∈ Jl := right_mem_Icc.mpr (by norm_num)
theorem zero_right : (0:ℝ) ∈ Jr := left_mem_Icc.mpr (by norm_num)
theorem minus_two : (-2:ℝ) ∈ J := left_mem_Icc.mpr (by norm_num)
theorem five : (5:ℝ) ∈ J := right_mem_Icc.mpr (by norm_num)

namespace Estimate
variable (h : Estimate D e M Y)
include h

theorem du (ht : t ∈ J) :
    HasDerivWithinAt (fun t => Y t 0) (D.B t * Y t 1) J t := planes_coord (h.line.2 _ ht) 0

theorem dV (ht : t ∈ J) :
    HasDerivWithinAt (transfer e Y) (weight e t * D.C t * Y t 0) J t := by
  have hd := planes_coord (h.line.2 _ ht) 1
  rw [pair_snd] at hd
  convert (weight_deriv e t).hasDerivWithinAt.fun_mul hd using 1
  · rfl
  ring

theorem cu : ContinuousOn (fun t => Y t 0) J :=
  fun _ ht => (h.du ht).continuousWithinAt

theorem cV : ContinuousOn (transfer e Y) J :=
  fun _ ht => (h.dV ht).continuousWithinAt

end Estimate
end Oscillator.Prescribe
end ReturnLaws
