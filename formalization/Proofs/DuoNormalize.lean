module

public import Statement
public import Proofs.DuoTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Projecting a reference frame and normalizing the cyclic row -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open ReturnLaws.Graded

def onto (A T : Op n) :=
  pairProj A * T * headProj n 2 + (1-pairProj A) * T * (1-headProj n 2)

def normalize (A T : Op n) (p : Row n) := T * liftOp n (test A p T).inverse

theorem onto_eq (ht : SplitPair A T) : onto A T = T := by
  rw [onto,sub_mul,one_mul,proj_mul ht,mul_assoc,head_sq,sub_mul,mul_assoc T,
    head_tail,mul_zero,sub_zero,← mul_add,add_sub_cancel,mul_one]

theorem onto_aligned (ht : SplitPair A T) (U : Op n) : Aligned A (onto A U) := by
  have hz : pairProj A * (1 - pairProj A) = 0 := by
    rw [mul_sub,mul_one,proj_sq ht,sub_self]
  rw [Aligned,onto,mul_add,add_mul]
  simp only [← mul_assoc,proj_sq ht,hz,zero_mul,add_zero]
  rw [mul_assoc _ (headProj n 2),head_sq,mul_assoc _ (1 - headProj n 2),tail_head,mul_zero,add_zero]

theorem lift_insert (hg : g ≤ n) (D : Op g) (v : Vec g) :
    liftOp n D (insertAt n g 0 v) = insertAt n g 0 (D v) := by
  rw [lift_apply,fst_insert hg,snd_upper hg,fuse,map_zero,add_zero]

theorem lift_comm (hg : g ≤ n) (D : Op g) :
    headProj n g * liftOp n D = liftOp n D * headProj n g := by
  apply ContinuousLinearMap.ext
  intro v
  change insertAt n g 0 (fstC g n (liftOp n D v)) = liftOp n D (insertAt n g 0 (fstC g n v))
  rw [fst_lift hg,lift_insert hg]

theorem normalized (ht : SplitPair A T) (hc : InversePair (test A p T) (test A p T).inverse) :
    SplitPair A (normalize A T p) ∧ test A p (normalize A T p) = 1 := by
  have hi : InversePair (test A p T).inverse (test A p T) := ⟨hc.2,hc.1⟩
  have hp := ht.2.1.prod (lift_valid ht.1 hi)
  constructor
  · apply of_aligned ht
    · unfold normalize; rw [hp.inv_eq]; exact hp
    rw [Aligned,normalize,← mul_assoc,proj_mul ht,mul_assoc,lift_comm ht.1,mul_assoc]
  · apply ContinuousLinearMap.ext
    intro v
    rw [test_eq,normalize,mul_apply_eq_comp,lift_insert ht.1,← test_eq,← mul_apply_eq_comp,hc.1]

theorem cd_onto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F S : E → Op n} {d : E}
    (ht : SplitPair (F d) T) (hf : ContDiffAt ℝ ∞ F d) (hs : ContDiffAt ℝ ∞ S d) :
    ContDiffAt ℝ ∞ (fun u => onto (F u) (S u)) d := by
  have hp := (proj_smooth ht).comp d hf
  exact ((hp.mul hs).mul contDiffAt_const).add
    (((contDiffAt_const.sub hp).mul hs).mul contDiffAt_const)

theorem cd_normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F S : E → Op n} {L : E → Row n} {d : E}
    (hc : InversePair (test (F d) (L d) (S d)) (test (F d) (L d) (S d)).inverse)
    (hf : ContDiffAt ℝ ∞ F d) (hs : ContDiffAt ℝ ∞ S d) (hl : ContDiffAt ℝ ∞ L d) :
    ContDiffAt ℝ ∞ (fun u => normalize (F u) (S u) (L u)) d := by
  have hu := ((inversePair_iff.mp hc).contDiffAt_map_inverse (n := ∞)).comp d (cd_test hf hl hs)
  exact hs.mul (((contDiffAt_const.clm_comp hu).clm_comp contDiffAt_const).add contDiffAt_const)

end Duo
end ReturnLaws
