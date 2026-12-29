module

public import Statement
public import Proofs.Abscissa
public import Proofs.GradeSplit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar factors of Cayley–Hamilton for the central estimate

The multiplication operator acts on complex-valued real-linear rows.
The estimate will remove one characteristic root at a time, counting multiplicity. -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}
open Polynomial

abbrev Functional (n : ℕ) := Vec n →L[ℝ] ℂ

def right (A : Op n) : Module.End ℂ (Functional n) where
  toFun L := L.comp A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem right_poly (A : Op n) (L : Functional n) (p : ℝ[X]) :
    (aeval (right A) p) L = L.comp (aeval A p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    ext x
    change a • L x = L (a • x)
    rw [map_smul]
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,hp,hq,ContinuousLinearMap.comp_add]
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,map_mul (aeval A),mul_comm _ Polynomial.X,map_mul (aeval (right A)),aeval_X,aeval_X,
      mul_apply_eq_comp,ih]
    rfl

def annihilates (A : Op n) (Z : Multiset ℂ) (L : Functional n) :=
  (aeval (right A) (Z.map (fun z => Polynomial.X - Polynomial.C z)).prod) L = 0

theorem full (A : Op n) (L : Functional n) : annihilates A (cp A).roots L := by
  unfold annihilates
  rw [← (IsAlgClosed.splits (cp A)).eq_prod_roots_of_monic (Matrix.charpoly_monic _),
    cp,Matrix.charpoly_map,aeval_map_algebraMap,right_poly,op_cayley,ContinuousLinearMap.comp_zero]

variable {U : Functional n}

theorem empty (h : annihilates A 0 U) : U = 0 := by
  simpa [annihilates] using h

def step (A : Op n) (z : ℂ) (U : Functional n) := U.comp A - z • U

theorem strip (h : annihilates A (z ::ₘ Z) U) : annihilates A Z (step A z U) := by
  unfold annihilates at *
  rw [Multiset.map_cons,Multiset.prod_cons,mul_comm,map_mul,mul_apply_eq_comp,
    map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one] at h
  exact h

theorem step_norm (A : Op n) (z : ℂ) (U : Functional n) :
    ‖step A z U‖ ≤ ‖U‖*(‖A‖+‖z‖) := by
  rw [step,mul_add,mul_comm ‖U‖ ‖z‖]
  exact (norm_sub_le _ _).trans (add_le_add (U.opNorm_comp_le A) (norm_smul_le z U))

end Frozen
end ReturnLaws
