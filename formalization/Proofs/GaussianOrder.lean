module

public import Statement
public import Proofs.Gaussian

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Order probability for two displaced normal variables -/

namespace Gaussian
variable {a b c x y z h : ℝ}

def integrand (z x : ℝ) := φ x * G (x+2*z)
def ordered (z : ℝ) := ∫ x, integrand z x

theorem integrand_range (z x : ℝ) : 0 ≤ integrand z x ∧ integrand z x ≤ N * φ x :=
  ⟨mul_nonneg (pos _).le (G_pos _), by rw [integrand,mul_comm]; gcongr
                                       exact (pos _).le
                                       exact G_le _⟩

theorem integrand_cont (z : ℝ) : Continuous (integrand z) :=
  cont.fun_mul (G_cont.comp (continuous_id.add continuous_const))

theorem integrand_int (z : ℝ) : Integrable (integrand z) := by
  apply (integrable.const_mul N).mono' (integrand_cont _).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (integrand_range z x).1]
    exact (integrand_range z x).2

theorem ordered_zero : ordered 0 = N * G 0 := by
  have h₁ : (∫ x, integrand 0 x) + (∫ x, integrand 0 (-x)) = N*N := by
    rw [← integral_add (integrand_int 0) ((integrand_int 0).comp_neg)]
    have he (x : ℝ) : integrand 0 x + integrand 0 (-x) = N * φ x := by
      simp only [integrand,mul_zero,add_zero,neg,G_neg,← mul_add,total]
      exact mul_comm _ _
    simp_rw [he]
    rw [integral_const_mul,integral]
  rw [integral_neg_eq_self (integrand 0)] at h₁
  rw [ordered,G_zero]
  linarith

theorem shifted_product (z x : ℝ) :
    φ x * φ (x+2*z) = Real.exp (-z^2) * φ (x+z)^2 := by
  rw [square,φ,φ,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem ordered_deriv (z : ℝ) :
    HasDerivAt ordered (2 * Real.exp (-z^2) * Real.sqrt Real.pi) z := by
  let f := fun z x => 2*(φ x * φ (x+2*z))
  have h₁ : ∀ᵐ (x : ℝ), ∀ t ∈ (Set.univ : Set ℝ), ‖f t x‖ ≤ 2 * φ x := by
    apply ae_of_all
    intro x t _
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t x from
      mul_nonneg (by norm_num) (mul_nonneg (pos _).le (pos _).le))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pos _).le (le_one _)) (by norm_num)
  have h₂ : ∀ᵐ (x : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun z => integrand z x) (f t x) t := by
    apply ae_of_all
    intro x t _
    have ht := ((hasDerivAt_id' t).const_mul 2).const_add x
    convert ((G_deriv (x+2*t)).comp t ht).const_mul (φ x) using 1
    · rfl
    · unfold f
      ring
  have hcont : Continuous (f z) := by unfold f φ; fun_prop
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand)
    (F' := f) univ_mem (Eventually.of_forall fun _ => (integrand_int _).aestronglyMeasurable)
    (integrand_int z) hcont.aestronglyMeasurable h₁ (integrable.const_mul 2) h₂).2
  have he : (∫ x, f z x) = 2 * Real.exp (-z^2) * Real.sqrt Real.pi := by
    simp_rw [f,shifted_product]
    rw [integral_const_mul,integral_const_mul,
      integral_add_right_eq_self (fun x => φ x^2) z,integral_sq,mul_assoc]
  rwa [he] at hd


theorem scaled (z : ℝ) : φ (Real.sqrt 2*z) = Real.exp (-z^2) := by
  rw [φ,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

theorem ordered_eq (z : ℝ) : ordered z = N * G (Real.sqrt 2*z) := by
  let f := fun t => N * G (Real.sqrt 2*t)
  have hd (t : ℝ) : HasDerivAt f (2 * Real.exp (-t^2) * Real.sqrt Real.pi) t := by
    convert ((G_deriv (Real.sqrt 2*t)).comp t
      ((hasDerivAt_id' t).const_mul (Real.sqrt 2))).const_mul N using 1
    · rfl
    rw [scaled,N_eq]
    linear_combination -Real.exp (-t^2)*Real.sqrt Real.pi *
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he (t : ℝ) : HasDerivAt (ordered - f) 0 t := by
    simpa only [sub_self] using (ordered_deriv t).sub (hd t)
  have he' := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) z 0
  simpa [f,ordered_zero,sub_eq_zero] using he'

theorem ordered_cdf (z : ℝ) : ordered z = 2 * Real.pi * Triple.cdf (Real.sqrt 2*z) := by
  rw [ordered_eq,← N_sq]
  change N * G (Real.sqrt 2*z) = N^2 * (G (Real.sqrt 2*z)/N)
  have := N_pos
  field_simp

theorem cdf_zero : Triple.cdf 0 = 1/2 := by
  change G 0 / N = _
  rw [G_zero]
  have := N_pos
  field_simp

theorem cdf_range (hx : 0 ≤ x) : Triple.cdf x ∈ Icc (1/2) 1 := by
  change G x / N ∈ Icc (1/2) 1
  exact ⟨(le_div_iff₀ N_pos).mpr (by linarith [G_zero,G_mono hx]),
    (div_le_one N_pos).mpr (G_le _)⟩

theorem cdf_lim : Tendsto Triple.cdf atTop (𝓝 1) := by
  have hh := G_lim.div_const N
  rw [div_self N_pos.ne'] at hh
  exact hh

end Gaussian
end ReturnLaws
