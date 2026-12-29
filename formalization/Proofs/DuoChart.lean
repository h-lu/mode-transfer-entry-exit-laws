module

public import Statement
public import Proofs.DuoObserve
public import Proofs.DuoFactor
public import Proofs.GradeBlocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An invertible observation chart for the two coprime factors -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open ReturnLaws.Graded

def chart (A : Op n) (p : Row n) (z : ℂ) (R : ℝ[X]) : Op n :=
  (insertAt n 2 0).comp ((observe A p 2).comp (aeval A R)) +
    (insertAt n (n-2) 2).comp ((observe A p (n-2)).comp (aeval A (quadratic z)))

structure Chart (A : Op n) (p : Row n) (z : ℂ) (R : ℝ[X]) : Prop where
  size : 3 ≤ n
  looks : Observes A p
  pair : Twin A z
  factor : (mat A).charpoly = quadratic z * R

namespace Chart
variable (h : Chart A p z R)
include h

theorem size' : 2 ≤ n := (show 2 ≤ 3 by decide).trans h.size

theorem fst (x : Vec n) : fstC 2 n (chart A p z R x) = observe A p 2 (aeval A R x) :=
  fst_fuse h.size' _ _

theorem snd (x : Vec n) : sndC 2 n (chart A p z R x) =
    observe A p (n-2) (aeval A (quadratic z) x) := snd_fuse h.size' _ _

theorem kills : aeval A (quadratic z) * aeval A R = 0 := by
  rw [← map_mul,← h.factor,op_cayley]

theorem kills' : aeval A R * aeval A (quadratic z) = 0 := by
  rw [aeval_swap,h.kills]

theorem fst_zero (hx : fstC 2 n (chart A p z R x) = 0) : aeval A R x = 0 := by
  rw [h.fst] at hx
  exact observe_zero h.looks (quad_degree z) (by decide) (DFunLike.congr_fun h.kills x) hx

theorem snd_zero (hx : sndC 2 n (chart A p z R x) = 0) : aeval A (quadratic z) x = 0 := by
  rw [h.snd] at hx
  exact observe_zero h.looks (degree_rest h.factor) (by have := h.size; omega)
    (DFunLike.congr_fun h.kills' x) hx

theorem invertible : (chart A p z R).IsInvertible := by
  apply Reduction.invertible_of_trivial_kernel
  intro x hx
  exact independent (h.pair.coprime h.factor) (h.snd_zero (by rw [hx,map_zero]))
    (h.fst_zero (by rw [hx,map_zero]))

theorem valid : InversePair (chart A p z R) (chart A p z R).inverse :=
  inversePair_iff.mpr h.invertible

theorem inv (x : Vec n) : chart A p z R ((chart A p z R).inverse x) = x :=
  DFunLike.congr_fun h.valid.1 x

theorem fst_invariant (hx : fstC 2 n (chart A p z R x) = 0) :
    fstC 2 n (chart A p z R (A x)) = 0 := by
  have he := aeval_swap A R X
  rw [aeval_X] at he
  rw [h.fst,show aeval A R (A x) = A (aeval A R x) from DFunLike.congr_fun he x,
    h.fst_zero hx,map_zero,map_zero]

theorem snd_invariant (hx : sndC 2 n (chart A p z R x) = 0) :
    sndC 2 n (chart A p z R (A x)) = 0 := by
  have he := aeval_swap A (quadratic z) X
  rw [aeval_X] at he
  rw [h.snd,show aeval A (quadratic z) (A x) = A (aeval A (quadratic z) x) from
    DFunLike.congr_fun he x,h.snd_zero hx,map_zero,map_zero]
end Chart

end Duo
end ReturnLaws
