module

public import Statement
public import Proofs.DuoGraph
public import Proofs.DuoChange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Solutions of the graph equation give actual smooth local splittings -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open Reduction

theorem right_block (hb : blockPart g B = B) (X : Op n) :
    blockPart g (X * B) = blockPart g X * B := by
  have ht : (1 - headProj n g) * B = B * (1 - headProj n g) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,block_comm hb]
  simp only [blockPart,add_mul,mul_assoc,ht,block_comm hb]

theorem solved {Y X : Op n} (h : graph g (Y,X) = 0) :
    Y * (1 + X) = (1 + X) * blockPart g (Y * (1 + X)) := by
  let Z := Y * (1 + X)
  let D := blockPart g Z
  let R := Z - X * D
  change blockPart g X + (R - blockPart g R) = 0 at h
  have hx := congrArg (blockPart g) h
  simp only [block_add,block_sub,block_idem,sub_self,add_zero,block_zero] at hx
  have hd : blockPart g R = D := by
    rw [show R = Z - X * D from rfl,block_sub,right_block (show blockPart g D = D from
      block_idem _ _),hx,zero_mul,sub_zero]
  rw [hx,zero_add,hd] at h
  change Z = (1 + X) * D
  rw [add_mul,one_mul,← sub_eq_iff_eq_add]
  exact sub_eq_zero.mp h

theorem local_split (h : SplitPair A T) :
    ∃ S : Op n → Op n, S A = T ∧ ContDiffAt ℝ ∞ S A ∧
      ∀ᶠ U in 𝓝 A, SplitPair U (S U) := by
  let Y := fun U : Op n => T.inverse * U * T
  have hy : ContDiff ℝ ∞ Y := (contDiff_const.mul contDiff_id).mul contDiff_const
  obtain ⟨X,hx,hc,he⟩ := implicit_graph h.1 h.2.2.1 h.2.2.2
  change X (Y A) = 0 at hx
  let S := fun U => T * (1 + X (Y U))
  have hs : ContDiffAt ℝ ∞ S A :=
    contDiffAt_const.mul (contDiffAt_const.add (hc.comp A hy.contDiffAt))
  have ht : S A = T := by simp only [S,hx,add_zero,mul_one]
  have hi : (S A).IsInvertible := by rw [ht]; exact inversePair_iff.mp h.2.1
  have hz : ContinuousAt (fun U => (S U).inverse * U * S U) A :=
    (((hi.contDiffAt_map_inverse (n := ∞)).comp A hs).continuousAt.mul
      continuousAt_id).mul hs.continuousAt
  have hl : Separated 2 ((S A).inverse * A * S A) := by rw [ht]; exact h.2.2.2
  refine ⟨S,ht,hs,?_⟩
  filter_upwards [hs.continuousAt.eventually hi.eventually_nhds,
    Separated.eventually (A := fun U => (S U).inverse * U * S U) (p := A) hl hz,(hy.continuous.tendsto A).eventually he] with U hu hv hw
  refine ⟨h.1,inversePair_iff.mpr hu,?_,hv⟩
  let D := blockPart 2 (Y U * (1 + X (Y U)))
  have hd : U * S U = S U * D := by
    have hvd : Y U * (1 + X (Y U)) = (1 + X (Y U)) * D := solved hw
    rw [show S U = T * (1 + X (Y U)) from rfl,mul_assoc T,← hvd]
    simp only [Y,← mul_assoc,h.2.1.1,one_mul]
  rw [mul_assoc,hd,← mul_assoc,(inversePair_iff.mpr hu).2,one_mul]
  exact block_idem _ _

theorem proj_smooth (h : SplitPair A T) : ContDiffAt ℝ ∞ pairProj A := by
  obtain ⟨S,ht,hs,he⟩ := local_split h
  have hi : (S A).IsInvertible := by rw [ht]; exact inversePair_iff.mp h.2.1
  have hu : ContDiffAt ℝ ∞ (fun B => (S B).inverse) A := hi.contDiffAt_map_inverse.comp A hs
  apply ((hs.mul (contDiffAt_const (c := headProj n 2))).mul hu).congr_of_eventuallyEq
  exact he.mono fun _ hb => projection hb

end Duo
end ReturnLaws
