module

public import Statement
public import Proofs.DuoProjection
public import Proofs.DuoPrimary
public import Proofs.GradeWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport of separated blocks and of the two observation rows -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open ReturnLaws.Graded

theorem block_of_comm (h : headProj n g * B = B * headProj n g) : blockPart g B = B := by
  have hu : (1 - headProj n g) * B = B * (1 - headProj n g) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h]
  rw [blockPart,h,hu,mul_assoc,mul_assoc B (1 - headProj n g),head_sq,tail_sq,← mul_add,
    add_sub_cancel,mul_one]

theorem block_product (hb : blockPart g B = B) (hh : blockPart g H = H) :
    blockPart g (B*H) = B*H := by
  apply block_of_comm
  rw [← mul_assoc,block_comm hb,mul_assoc,block_comm hh,← mul_assoc]

theorem group_mul (hg : g ≤ n) (hb : blockPart g B = B) (H : Op n) :
    groupBlock g (B*H) = groupBlock g B * groupBlock g H := by
  apply ContinuousLinearMap.ext
  intro v
  exact fst_block hg hb (H (insertAt n g 0 v))

theorem lower_mul (hg : g ≤ n) (hb : blockPart g B = B) (H : Op n) :
    lowerBlock g (B*H) = lowerBlock g B * lowerBlock g H := by
  apply ContinuousLinearMap.ext
  intro v
  exact snd_block hg hb (H (insertAt n (n-g) g v))

theorem group_inverse (hg : g ≤ n) (ht : blockPart g T = T) (hu : blockPart g U = U)
    (hi : InversePair T U) : InversePair (groupBlock g T) (groupBlock g U) := by
  rw [InversePair,← group_mul hg ht,← group_mul hg hu,hi.1,hi.2]
  exact ⟨ContinuousLinearMap.ext (fst_insert hg),ContinuousLinearMap.ext (fst_insert hg)⟩

theorem lower_inverse (hg : g ≤ n) (ht : blockPart g T = T) (hu : blockPart g U = U)
    (hi : InversePair T U) : InversePair (lowerBlock g T) (lowerBlock g U) := by
  rw [InversePair,← lower_mul hg ht,← lower_mul hg hu,hi.1,hi.2]
  exact ⟨ContinuousLinearMap.ext (snd_insert hg),ContinuousLinearMap.ext (snd_insert hg)⟩

theorem separated_conjugate (hg : g ≤ n) (hb : blockPart g B = B) (hs : Separated g B)
    (ht : blockPart g T = T) (hu : blockPart g U = U) (hi : InversePair T U) :
    Separated g (U * B * T) := by
  unfold Separated Below
  rw [group_mul hg (block_product hu hb),group_mul hg hu,
    (group_inverse hg ht hu hi).similar,lower_mul hg (block_product hu hb),
    lower_mul hg hu,(lower_inverse hg ht hu hi).similar]
  exact hs

def Aligned (A T : Op n) := pairProj A * T = T * headProj n 2

theorem between_aligned (hi : InversePair T T.inverse) (ht : Aligned A T) (hu : Aligned A U) :
    blockPart 2 (T.inverse * U) = T.inverse * U := by
  have hl : T.inverse * pairProj A = headProj n 2 * T.inverse := by
    rw [← mul_one (T.inverse * pairProj A),← hi.1,← mul_assoc,mul_assoc T.inverse,ht,
      ← mul_assoc,hi.2,one_mul]
  apply block_of_comm
  rw [← mul_assoc,← hl,mul_assoc,hu,mul_assoc]

theorem of_aligned (ht : SplitPair A T) (hi : InversePair U U.inverse) (hu : Aligned A U) :
    SplitPair A U := by
  have hx := between_aligned ht.2.1 (proj_mul ht) hu
  have hy := between_aligned hi hu (proj_mul ht)
  have hz : InversePair (T.inverse * U) (U.inverse * T) :=
    (show InversePair T.inverse T from ⟨ht.2.1.2,ht.2.1.1⟩).prod hi
  have he : U.inverse * A * U =
      (U.inverse * T) * (T.inverse * A * T) * (T.inverse * U) := by
    simp only [← mul_assoc]
    rw [mul_assoc U.inverse T,ht.2.1.1,mul_one,mul_assoc _ T,ht.2.1.1,mul_one]
  refine ⟨ht.1,hi,?_⟩
  rw [he]
  exact ⟨block_product (block_product hy ht.2.2.1) hx,
    separated_conjugate ht.1 ht.2.2.1 ht.2.2.2 hx hy hz⟩

theorem test_change (ht : SplitPair A T) (hu : SplitPair A U) (p : Row n) :
    test A p U = test A p T * groupBlock 2 (T.inverse * U) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp,test_eq,test_eq,← insert_top ht.1 (coordinates ht hu),
    ← mul_apply_eq_comp,← mul_assoc,ht.2.1.1,one_mul]

theorem test_transfer (ht : SplitPair A T) (hu : SplitPair A U)
    (hc : InversePair (test A p T) (test A p T).inverse) :
    InversePair (test A p U) (test A p U).inverse := by
  have hz : InversePair (T.inverse * U) (U.inverse * T) :=
    (show InversePair T.inverse T from ⟨ht.2.1.2,ht.2.1.1⟩).prod hu.2.1
  have hi := hc.prod (group_inverse ht.1 (coordinates ht hu) (coordinates hu ht) hz)
  rw [test_change ht hu,hi.inv_eq]
  exact hi

end Duo
end ReturnLaws
