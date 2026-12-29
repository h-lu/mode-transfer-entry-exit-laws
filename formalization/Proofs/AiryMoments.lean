module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The odd half-line moments in a saddle expansion -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

def base (b : ℂ) (n : ℕ) (t : ℝ) := (t:ℂ)^n * exp (-b*(t:ℂ)^2)
def density (b : ℂ) (n : ℕ) (t : ℝ) := t^n * Real.exp (-b.re*t^2)

theorem density_int (hb : 0 < c.re) (n : ℕ) : IntegrableOn (density c n) (Ioi (0:ℝ)) := by
  simpa only [Real.rpow_natCast] using!
    integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem base_norm (c : ℂ) (n : ℕ) (ht : 0 ≤ t) :
    ‖base c n t‖ = density c n t := by
  rw [base,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg ht,norm_cexp_neg_mul_sq]
  rfl

theorem base_int (hb : 0 < c.re) (n : ℕ) : IntegrableOn (base c n) (Ioi (0:ℝ)) := by
  have h : Continuous (base c n) := by unfold base; fun_prop
  apply (density_int hb n).mono' h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (base_norm c n (le_of_lt ht)).le

theorem base_limit (hb : 0 < c.re) (n : ℕ) :
    Tendsto (base c n) atTop (𝓝 0) := by
  have hv := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (1/c.re)] with t ht he
  rw [base_norm c n ht,density]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) ht]

theorem odd_one (hb : 0 < c.re) : (∫ t in Ioi (0:ℝ), base c 1 t) = (2*c)⁻¹ := by
  simpa only [base,pow_one] using integral_mul_cexp_neg_mul_sq hb

theorem odd_three (hb : 0 < c.re) :
    (∫ t in Ioi (0:ℝ), base c 3 t) = (2*c^2)⁻¹ := by
  have hc : c ≠ 0 := by intro he; simp [he] at hb
  let F := fun z : ℂ => -(2*c)⁻¹ * (z^2 + c⁻¹) * exp (-c*z^2)
  have hv (z : ℂ) : HasDerivAt F (z^3*exp (-c*z^2)) z := by
    apply ((((hasDerivAt_pow 2 z).add_const c⁻¹).const_mul (-(2*c)⁻¹)).mul
      ((hasDerivAt_pow 2 z).const_mul (-c)).cexp).congr_deriv
    field_simp
    ring
  have ht : Tendsto (fun t : ℝ => F t) atTop (𝓝 0) := by
    have hh := ((base_limit hb 2).add ((base_limit hb 0).const_mul c⁻¹)).const_mul (-(2*c)⁻¹)
    simp only [mul_zero,add_zero] at hh
    refine hh.congr fun t => ?_
    unfold F base
    ring
  have hf (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt (fun s : ℝ => F s) (base c 3 t) t :=
    (hv t).comp_ofReal
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hf (base_int hb 3) ht]
  simp [F]
  field_simp

end Airy
end ReturnLaws
