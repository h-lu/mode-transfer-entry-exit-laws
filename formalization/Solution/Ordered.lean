module

public import Statement
public import Proofs.ConstantGap
public import Proofs.ScaleTail
public import Proofs.OrderedLower

@[expose] public section
noncomputable section

namespace ReturnLaws

/-- Proposition 4.2, including sharpness for the same gap and the uniform
two-block test with all prescribed positive bounds. -/
theorem leaderWidth : WidthSpec := by
  intro a b hab
  exact ⟨fun n _ H hk M hM => Leaders.valid_bounds hk hab hM n H M,
    Excursion.sharp hab.le, fun _ hn _ hM _ hL _ hg => Blocks.one_change hn hab hM hL hg⟩

/-- Equation (4.5), including necessity for prescribed rates and sharpness at
each order, with no restriction on meetings of the maximal rates. -/
theorem manyMeetings : ManySpec := by
  refine ⟨?_,Excursion.constant_sharp⟩
  intro n k hk a b hab M _ L hL
  exact ⟨⟨Blocks.manyK k a b L,Blocks.manyK_pos (by omega) _ _ _,
    fun _ he _ hd => hd.many_upper hk hab hL he⟩,
    fun _ hf _ hr => Blocks.many_uniform hk hab hL hf hr⟩

/-- Theorem 4.3 with the signed expansion, absolute mass and remainder
estimates, and the fixed observation interval of Appendix B.2. -/
theorem orderedPaths : OrderedSpec := by
  intro r hr
  exact ⟨FiniteOrder.upper hr,FiniteOrder.admissible r,FiniteOrder.sharp r⟩

end ReturnLaws
