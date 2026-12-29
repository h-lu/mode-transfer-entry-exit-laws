module

public import Statement
public import Proofs.SignedBranch
public import Proofs.BranchBand

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Evaluation of the characteristic polynomial of the signed circle -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem D_entry (i j : Fin k) : mat (G.D₀ G.c) i j = if i=j then G.slopes i else 0 := by
  split_ifs with he
  · subst j; rfl
  exact hc.diag (Ioo_subset_Icc_self hc.short.center) he

theorem circle_entry (t : ℝ) (i j : Fin k) :
    mat (G.circle m t) i j =
      (if i = j then t*G.slopes i else 0) + (if i.val+1=j.val then 1 else 0) +
      if i=G.hi ∧ j=G.lo then G.corner m else 0 := by
  rw [circle,mat_add,mat_add,mat_smul,mat_smul,Matrix.add_apply,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,hc.D_entry,shiftMatrix,
    mat_op,Matrix.of_apply,mat_entry,outer,ContinuousLinearMap.smulRight_apply]
  change _ + _ + G.corner m * coordinate i (coordinate G.lo (axis j) • axis G.hi) = _
  rw [map_smul,coord_axis,coord_axis,smul_eq_mul]
  by_cases hi : i = G.hi <;> by_cases hj : j = G.lo <;> simp [hi,hj,eq_comm (a := G.lo),mul_ite]

theorem polynomial (t : ℝ) (z : ℂ) :
    (cp (G.circle m t)).eval z = G.characteristic t z - ↑(G.corner m) := by
  rw [cp,Matrix.eval_charpoly]
  apply Branch.corner_det G.dim_pos (Branch.line G.slopes t) z (G.corner m) G.lo G.hi hc.lo hc.hi
  intro i j
  rw [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.map_apply,hc.circle_entry,
    band,Matrix.of_apply,Branch.line]
  simp only [show ∀ x, algebraMap ℝ ℂ x = (x:ℂ) from fun _ => rfl]
  split_ifs <;> push_cast <;> ring

theorem polynomial_eq (t : ℝ) :
    cp (G.circle m t) = equation (Branch.line G.slopes t) (G.corner m) := by
  apply Polynomial.funext
  intro z
  rw [hc.polynomial,eval_equation]
  rfl

theorem absc_eq (t : ℝ) : absc (G.circle m t) = (G.leading m t).re := by
  have hz := (hc.rightmost_sel t).1
  apply le_antisymm
  · obtain ⟨w,hw,he⟩ := absc_attained G.dim_pos (G.circle m t)
    rw [← he]
    exact hz.2.2 w (by rwa [hc.polynomial,sub_eq_zero] at hw)
  exact re_le_absc (by rw [hc.polynomial,hz.2.1,sub_self])

end Chain

end Graded
end ReturnLaws
