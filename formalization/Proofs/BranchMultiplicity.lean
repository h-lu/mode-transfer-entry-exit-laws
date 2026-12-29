module

public import Statement
public import Proofs.BranchDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Simple roots and the half-plane containing a critical point -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem equation_deriv (d : Fin k → ℝ) (g : ℂ) :
    (equation d g).derivative = (base d).derivative := by simp [equation]

theorem simple (hk : 0 < k) (hz : product d z = g) (hs : slope d z ≠ 0) :
    (equation d g).rootMultiplicity z = 1 := by
  have he := (monic hk d g).ne_zero
  have hh := (rootMultiplicity_pos he).mpr (show IsRoot (equation d g) z by
    rw [IsRoot,eval_equation,hz,sub_self])
  by_contra hn
  have ht := ((one_lt_rootMultiplicity_iff_isRoot he).mp
    (show 1 < (equation d g).rootMultiplicity z by omega)).2
  rw [IsRoot,equation_deriv] at ht
  exact hs ht

theorem double (hk : 0 < k) (hz : product d z = g) (hs : slope d z = 0)
    (ht : (base d).derivative.derivative.eval z ≠ 0) :
    (equation d g).rootMultiplicity z = 2 := by
  have hm := (monic hk d g).ne_zero
  have he : 1 < (equation d g).rootMultiplicity z := by
    rw [one_lt_rootMultiplicity_iff_isRoot hm,IsRoot,eval_equation,hz,sub_self,IsRoot,
      equation_deriv]
    exact ⟨rfl,hs⟩
  by_contra hn
  have hv := isRoot_iterate_derivative_of_lt_rootMultiplicity
    (show 2 < (equation d g).rootMultiplicity z by omega)
  change (equation d g).derivative.derivative.eval z = 0 at hv
  rw [equation_deriv] at hv
  exact ht hv

theorem Top.critical_le (hz : Top d g z) (hk : 0 < k) (hs : slope d w = 0) :
    w.re ≤ z.re := by
  have he := (monic hk d g).ne_zero
  have hd : 0 < (equation d g).degree := by
    rw [degree_eq_natDegree he,equation,natDegree_sub_C,degree_base]
    exact_mod_cast hk
  have hw : w ∈ (equation d g).derivative.rootSet ℂ := by
    rw [mem_rootSet,coe_aeval_eq_eval,equation_deriv]
    refine ⟨?_,hs⟩
    intro h
    have hh := eq_C_of_derivative_eq_zero h
    have hn := congrArg natDegree hh
    rw [degree_base,natDegree_C] at hn
    omega
  have hc : Convex ℝ {x : ℂ | x.re ≤ z.re} :=
    convex_halfSpace_le Complex.reCLM.isLinear _
  have hm : (equation d g).rootSet ℂ ⊆ {x : ℂ | x.re ≤ z.re} := by
    intro x hx
    rw [mem_rootSet,coe_aeval_eq_eval,eval_equation,sub_eq_zero] at hx
    exact hz.upper _ hx.2
  exact convexHull_min hm hc (rootSet_derivative_subset_convexHull_rootSet hd hw)

end Branch
end ReturnLaws
