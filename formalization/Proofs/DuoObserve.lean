module

public import Statement
public import Proofs.Coprime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Truncated cyclic observations on the kernel of an annihilating polynomial -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

def Observes (A : Op n) (p : Row n) := ∀ x, (∀ j : ℕ, p ((A^j) x) = 0) → x = 0

def observe (A : Op n) (p : Row n) (m : ℕ) : Vec n →L[ℝ] Vec m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => p.comp (A^j.val))

theorem observed (A : Op n) (p : Row n) (j : Fin m) (x : Vec n) :
    coordinate j (observe A p m x) = p ((A^j.val) x) := rfl

theorem row_vanish (h : observe A p m x = 0) (hq : Q.natDegree < m) :
    p (aeval A Q x) = 0 := by
  rw [Q.as_sum_range_C_mul_X_pow,map_sum,sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := (Finset.mem_range.mp hj).trans_le hq
  have he := congrArg (coordinate (⟨j,hj'⟩ : Fin m)) h
  rw [observed,map_zero] at he
  simp only [map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
    mul_apply_eq_comp,smul_apply,map_smul]
  change _ * p ((A^j) x) = 0
  exact mul_eq_zero_of_right _ he

theorem aeval_swap (A : Op n) (Q R : ℝ[X]) :
    aeval A Q * aeval A R = aeval A R * aeval A Q := by
  rw [← map_mul,← map_mul,mul_comm Q]

theorem observe_zero (ho : Observes A p) (hm : P.natDegree = m) (hp : 0 < m)
    (hx : aeval A P x = 0) (he : observe A p m x = 0) : x = 0 := by
  apply ho
  intro j
  have hs := congrArg (aeval A) (EuclideanDomain.mod_add_div (X^j : ℝ[X]) P)
  rw [map_add,map_mul,aeval_swap,map_pow,aeval_X] at hs
  rw [← hs,add_apply,mul_apply_eq_comp,hx,map_zero,add_zero]
  exact row_vanish he ((natDegree_mod_lt _ (by omega : P.natDegree ≠ 0)).trans_eq hm)

theorem independent (hc : IsCoprime P Q) (hp : aeval A P x = 0) (hq : aeval A Q x = 0) :
    x = 0 := by
  obtain ⟨u,v,hu⟩ := hc
  have hv := congrArg (aeval A) hu
  rw [map_add,map_mul,map_mul,map_one] at hv
  have ht := DFunLike.congr_fun hv x
  simpa only [add_apply,mul_apply_eq_comp,hp,hq,map_zero,add_zero] using! ht.symm

end Duo
end ReturnLaws
