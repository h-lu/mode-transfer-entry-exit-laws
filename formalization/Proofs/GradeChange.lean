module

public import Statement
public import Proofs.GradeCoefficients

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Omitted first and second powers of the inverse scale -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def Jump (G : Graded n g q) (k : ℕ) (S : Scale q) (C : ℝ) :=
  ∀ i j, ∀ l < G.count i j,
    |G.perturb (gradeOrder k) S.ξ S.e i j l - G.perturb (gradeOrder k) S.ξ 0 i j l| ≤ C*S.e

theorem Short.jump (hs : G.Short k a b) (ζ L : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, G.Jump k S C := by
  filter_upwards [hs.perturb_uniform (gradeOrder k)] with C hh
  filter_upwards [((G.scale_xi k ζ L).prodMk_nhds (G.scale_e₀ k ζ L)).eventually hh,
    G.scale_ok k ζ L] with S h hS
  simpa only [Jump,abs_of_pos hS.eps] using h

theorem ScaleOK.low_power (hS : G.ScaleOK k ζ L S)
    (hR : 1 ≤ R) (hz : 0 ≤ z) (ha : S.α ≤ R*z) (hm : 1 ≤ m) (hm' : m ≤ 2) :
    z^m * (S.e/S.α^m) ≤ R*S.η*z^2 := by
  have he := hS.eps
  have hp := hS.pos
  interval_cases m
  · rw [pow_one,pow_one,Scale.η]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ha hz]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS.eta_pos.le hR) (sq_nonneg _)

theorem Jump.low (h : G.Jump k S C) (hS : G.ScaleOK k ζ L S) (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hz : 0 ≤ z) (ha : S.α ≤ R*z) :
    ‖G.attenuate z (G.coeffs k S S.e) - G.attenuate z (G.retained k S)‖ ≤
      C*R*S.η*z^2 := by
  have hη := hS.eta_pos
  have hh : 0 ≤ C*R*S.η*z^2 := by positivity
  apply coeff_norm hh
  intro i j l
  simp only [Pi.sub_apply,attenuate,retained,partialChange,coeffs]
  by_cases hu : 3 ≤ G.count i j-l.val
  · rw [ite_eq_left hu,sub_self,abs_zero]; exact hh
  by_cases hl : l.val < G.count i j
  · simp only [ite_eq_right hu,ite_eq_left hl]
    rw [← mul_sub,← sub_div,abs_mul,abs_of_nonneg (pow_nonneg hz _),abs_div,
      abs_of_pos (pow_pos hS.pos _)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (h i j l hl) (pow_pos hS.pos _).le) (pow_nonneg hz _)) ?_
    rw [mul_div_assoc,mul_left_comm, mul_assoc C, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hS.low_power hR hz ha (Nat.sub_pos_of_lt hl) (by omega)) hC
  simp only [ite_eq_right hl,sub_self,abs_zero]
  exact hh


theorem Jump.central (h : G.Jump k S C) (hS : G.ScaleOK k ζ L S) (hC : 0 ≤ C) (ha : S.α ≤ 1) :
    ‖G.coeffs k S S.e - G.retained k S‖ ≤ C*S.η := by
  have he := h.low hS hC (R := 1) le_rfl zero_le_one (by simpa)
  rwa [attenuate_one (G.coeffs_supported _ _ _),attenuate_one (G.retained_supported _ _),
    one_pow,mul_one,mul_one] at he

theorem Jump.total (h : G.Jump k S C) (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hS : G.ScaleOK k ζ L S) (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hz : z ∈ Icc (0:ℝ) 1) (ha : S.α ≤ R*z) :
    ‖G.attenuate z (G.coeffs k S S.e) - G.attenuate z (G.coeffs k S 0)‖ ≤
      C*R*S.η*z^2 + z^3 * (L^k + L^k) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (G.attenuate z (G.retained k S)) _).trans
  apply add_le_add (h.low hS hC hR hz.1 ha)
  exact (G.partial_decay hz _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hs.coeff_bound hr hS (by simp)) (hs.coeff_bound hr hS (by simp)))
    (pow_nonneg hz.1 _))

end Graded
end ReturnLaws
