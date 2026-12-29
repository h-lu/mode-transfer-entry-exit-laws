module

public import Statement
public import Proofs.BranchHalf

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform domination on a half-line using the two extra factors -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

namespace Peak
variable (hd : Peak d i)
include hd

theorem separation (r : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ j, j ≠ i → 2*r+1 ≤ R*(-d j) := by
  have he : ∀ᶠ R : ℝ in atTop, ∀ j, j ≠ i → 2*r+1 ≤ R*(-d j) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    have hp := neg_pos.mpr (hd.neg j hj)
    exact (eventually_ge_atTop ((2*r+1)/(-d j))).mono fun _ hu _ =>
      (div_le_iff₀ hp).mp hu
  exact ((eventually_ge_atTop 1).and he).exists

theorem tail (hk : 3 ≤ k) (hr : 1 ≤ r) (hg : ‖g‖ < r) {R : ℝ}
    (hR : 1 ≤ R) (hs : ∀ j, j ≠ i → 2*r+1 ≤ R*(-d j)) (ht : R ≤ t) :
    ‖shift d g t‖ * t^2 ≤ r*R^2 := by
  have hp : 0 < R := by linarith
  have hu : 1 ≤ t/R := (le_div_iff₀ hp).mpr (by simpa)
  let z := shift d g t
  have hz : product (line d t) z = g := (top (by omega) _ _).root
  have hle : -(2*r) ≤ z.re := (abs_le.mp
    ((Complex.abs_re_le_norm z).trans (hd.close (hp.le.trans ht) hg hr))).1
  let S := Finset.univ.erase i
  have hb (j) (hj : j ∈ S) : t/R ≤ ‖z - line d t j‖ := by
    have hf := mul_le_mul_of_nonneg_left (hs j (Finset.mem_erase.mp hj).1)
      (zero_le_one.trans hu)
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hf
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.ofReal_re,line]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r by linarith)]
  have hn : 2 ≤ S.card := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  have he : (t/R)^2 ≤ ∏ j ∈ S, ‖z-line d t j‖ := by
    apply (pow_le_pow_right₀ hu hn).trans
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans hu) hb
  have hx : ‖z‖ * (t/R)^2 ≤ r := by
    apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
    have h0 := congrArg norm hz
    rw [norm_product,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h0
    rw [show line d t i = 0 by simp [line,hd.zero],Complex.ofReal_zero,sub_zero] at h0
    exact h0.le.trans hg.le
  rw [div_pow,← mul_div_assoc] at hx
  exact (div_le_iff₀ (pow_pos hp 2)).mp hx

theorem majorant (hk : 3 ≤ k) (hr : 1 ≤ r) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ g : ℂ, ‖g‖ < r → ∀ t : ℝ, 0 ≤ t → ‖shift d g t‖ ≤ B t := by
  obtain ⟨R,hR,hs⟩ := hd.separation r
  have hp : 0 < r := by linarith
  refine ⟨fun t => (2*r + 2*r*R^2) * (1+t^2)⁻¹,
    integrable_inv_one_add_sq.const_mul _,fun g hg t ht => ?_⟩
  have hm := hd.close ht hg hr
  have he : ‖shift d g t‖ * t^2 ≤ 2*r*R^2 := by
    rcases le_total R t with h|h
    · exact (hd.tail hk hr hg hR hs h).trans (by gcongr; linarith)
    gcongr
  dsimp only
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one]
  exact add_le_add hm he

end Peak

end Branch
end ReturnLaws
