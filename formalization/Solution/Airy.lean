module

public import Statement
public import Proofs.AiryUniform

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

open Airy

/-- Lemma G.1. Both half intervals use the same compact-family bound.
The intermediate cut is strictly inside the oscillatory interval. -/
theorem twoTurns : Airy.Spec := by
  intro a b _ K hc
  let _ := Member.compact hc
  obtain ⟨M,hM,hl,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((leftSide a b K).controls.and (rightSide a b K).controls)).exists
  refine ⟨max (Member.pairCost M) (Member.bridgeCost a b M),
    lt_max_of_lt_left (Member.pairCost_pos hM),?_⟩
  apply (Member.sixth a b M).mono
  intro η hη Q hQ
  obtain ⟨h,hh,hu,rfl,hp⟩ := hη
  obtain ⟨hd,l,r,ht⟩ := hc.1 Q hQ
  let i : Member a b K := ⟨Q,hQ,hd,l,r,ht⟩
  exact i.combined (hl i) (hr i) hh hu hp (le_max_left _ _) (le_max_right _ _)

end ReturnLaws
