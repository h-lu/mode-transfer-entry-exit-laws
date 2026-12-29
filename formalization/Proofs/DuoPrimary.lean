module

public import Statement
public import Proofs.DuoBlock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A separated real plane with a prescribed cyclic row -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open ReturnLaws.Graded

def test (A : Op n) (p : Row n) (T : Op n) :=
  let Y := T.comp (insertAt n 2 0)
  rows (p.comp Y) ((p.comp A).comp Y)

theorem test_eq (A : Op n) (p : Row n) (T : Op n) (v : Vec 2) :
    test A p T v = observe A p 2 (T (insertAt n 2 0 v)) := by
  ext j
  change coordinate j (test A p T v) = coordinate j (observe A p 2 (T (insertAt n 2 0 v)))
  rw [observed]
  fin_cases j <;> simp [test,rows,outer,axis]

namespace Chart
variable (h : Chart A p z R)
include h

theorem tail : cp (lowerBlock 2 (chart A p z R * A * (chart A p z R).inverse)) =
    R.map (algebraMap ℝ ℂ) := by
  have he := cp_blocks h.size' h.diagonal
  have hv : InversePair (chart A p z R).inverse (chart A p z R) := ⟨h.valid.2,h.valid.1⟩
  rw [hv.similar,h.head,Twin.cp_factor h.factor] at he
  exact mul_left_cancel₀ (show cp (companion z) ≠ 0 from (Matrix.charpoly_monic _).ne_zero) he.symm

theorem separated :
    Separated 2 (chart A p z R * A * (chart A p z R).inverse) := by
  intro u hu w hw
  rw [h.head] at hu
  rw [h.tail] at hw
  have ht := h.pair.separates h.factor hw
  rcases root_iff.mp hu with rfl|rfl <;> exact ht

theorem split : SplitPair A (chart A p z R).inverse := by
  simp only [SplitPair,h.invertible.inverse_inverse]
  exact ⟨h.size',⟨h.valid.2,h.valid.1⟩,h.diagonal,h.separated⟩

theorem cyclic :
    InversePair (test A p (chart A p z R).inverse) (test A p (chart A p z R).inverse).inverse := by
  apply inversePair_iff.mpr
  apply Reduction.invertible_of_trivial_kernel
  intro v hv
  rw [test_eq] at hv
  have hy := h.snd_zero (x := (chart A p z R).inverse (insertAt n 2 0 v))
    (by rw [h.inv,snd_upper h.size'])
  have he := observe_zero h.looks (quad_degree z) (by decide) hy hv
  have ht := congrArg (fun x => fstC 2 n (chart A p z R x)) he
  simpa only [h.inv,fst_insert h.size',map_zero] using ht
end Chart

theorem Twin.real_split (ht : Twin A z) (hn : 3 ≤ n) (ho : Observes A p) :
    ∃ T, SplitPair A T ∧ InversePair (test A p T) (test A p T).inverse := by
  obtain ⟨R,he⟩ := ht.divides
  have hc : Chart A p z R := ⟨hn,ho,ht,he⟩
  exact ⟨_,hc.split,hc.cyclic⟩

end Duo
end ReturnLaws
