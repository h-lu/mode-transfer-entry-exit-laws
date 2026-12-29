module

public import Statement
public import Proofs.BranchGap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Contraction of all the nonextreme factors in the leading half-plane -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem product_error (S : Finset (Fin k)) (f : Fin k → ℂ) (hf : ∀ j ∈ S, ‖f j‖ ≤ 1) :
    ‖(∏ j ∈ S, f j)-1‖ ≤ ∑ j ∈ S, ‖f j-1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,add_comm]
    have he (a b : ℂ) : a*b-1 = a*(b-1)+(a-1) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (hf j (Finset.mem_insert_self _ _))) (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h))))
      le_rfl

theorem factor_strict (hx : x ≤ w.re) (hn : w ≠ x) (ha : a < x) :
    x-a < ‖w-(a:ℂ)‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_sq]
  rcases hx.eq_or_lt with h|h
  · have hi : w.im ≠ 0 := fun hi => hn (Complex.ext h.symm hi)
    rw [h]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hi)
  nlinarith [sq_nonneg w.im]

theorem ratio_lt (hx : x ≤ w.re) (hn : w ≠ x)
    (hl : ∀ j, j ≠ i → d j < x) (hp : ∃ j, j ≠ i) :
    ‖(∏ j ∈ Finset.univ.erase i, ((x:ℂ)-d j)/(w-d j))-1‖ <
      ‖w-(x:ℂ)‖ * ∑ j ∈ Finset.univ.erase i, (x-d j)⁻¹ := by
  have hq (j : Fin k) (hj : j ∈ Finset.univ.erase i) := hl j (Finset.mem_erase.mp hj).1
  have he (j : Fin k) (hj : j ∈ Finset.univ.erase i) :
      0 < ‖w-d j‖ := (sub_pos.mpr (hq j hj)).trans (factor_strict hx hn (hq j hj))
  apply lt_of_le_of_lt (product_error _ _ ?_)
  · rw [Finset.mul_sum]
    obtain ⟨j,hj⟩ := hp
    apply Finset.sum_lt_sum_of_nonempty ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩
    intro l hl'
    rw [div_sub_one (norm_pos_iff.mp (he l hl')),sub_sub_sub_cancel_right,norm_div,
      norm_sub_rev,← div_eq_mul_inv]
    exact div_lt_div_of_pos_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (sub_pos.mpr (hq l hl'))
      (factor_strict hx hn (hq l hl'))
  · intro j hj
    rw [norm_div,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr (hq j hj).le)]
    exact (div_le_one (he j hj)).mpr (factor_strict hx hn (hq j hj)).le

end Branch
end ReturnLaws
