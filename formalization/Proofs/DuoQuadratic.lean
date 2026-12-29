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

/-! ## The real companion polynomial of a conjugate or double leading root -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

def companion (z : ℂ) : Op 2 := op ![![0,1],![-Complex.normSq z,2*z.re]]

def quadratic (z : ℂ) : ℝ[X] := (mat (companion z)).charpoly

theorem companion_formula (z : ℂ) :
    quadratic z = X^2-C (2*z.re)*X+C (Complex.normSq z) := by
  rw [quadratic,Matrix.charpoly_fin_two]
  simp [companion,Matrix.trace_fin_two,Matrix.det_fin_two]

theorem quad_monic (z : ℂ) : (quadratic z).Monic := Matrix.charpoly_monic _
theorem quad_degree (z : ℂ) : (quadratic z).natDegree = 2 := by
  rw [quadratic,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]

theorem expand (z : ℂ) :
    (quadratic z).map (algebraMap ℝ ℂ) = (X-C z)*(X-C (conj z)) := by
  apply Polynomial.funext
  intro w
  rw [companion_formula]
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,
    map_C,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    show ∀ r, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl]
  apply Complex.ext <;> simp [Complex.normSq_apply, pow_two] <;> ring

theorem roots (z : ℂ) : cp (companion z) = (X-C z)*(X-C (conj z)) := by
  rw [cp,Matrix.charpoly_map,← expand]
  rfl

structure Twin (A : Op n) (z : ℂ) : Prop where
  root : (cp A).eval z = 0
  second : (cp A).eval (conj z) = 0
  first_count : (cp A).rootMultiplicity z = if z.im = 0 then 2 else 1
  second_count : (cp A).rootMultiplicity (conj z) = if z.im = 0 then 2 else 1
  rest : ∀ w : ℂ, (cp A).eval w = 0 → w ≠ z → w ≠ conj z → w.re < z.re

theorem Twin.divides (h : Twin A z) : quadratic z ∣ (mat A).charpoly := by
  rw [← Polynomial.map_dvd_map' (algebraMap ℝ ℂ),expand,← Matrix.charpoly_map]
  change (X-C z)*(X-C (conj z)) ∣ cp A
  by_cases hi : z.im = 0
  · rw [Complex.conj_eq_iff_im.mpr hi,← sq,← le_rootMultiplicity_iff
      (show cp A ≠ 0 from (Matrix.charpoly_monic _).ne_zero),h.first_count,ite_eq_left hi]
  have hh : IsCoprime (X-C z) (X-C (conj z)) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (Ne.symm (mt Complex.conj_eq_iff_im.mp hi))))
  exact hh.mul_dvd (dvd_iff_isRoot.mpr h.root) (dvd_iff_isRoot.mpr h.second)

end Duo
end ReturnLaws
