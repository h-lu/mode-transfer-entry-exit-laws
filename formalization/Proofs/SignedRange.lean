module

public import Statement
public import Proofs.SignedSimple
public import Proofs.BranchThreshold

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The two moving real cuts and the complete leading spectrum -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

structure PairRange (G : Graded n k 0) (m : ℕ) (l r : ℝ) : Prop where
  left : l < 0
  right : 0 < r
  between : ∀ t ∈ Ioo l r, 0 < (G.leading m t).im
  ends : ∀ t, t = l ∨ t = r → (G.leading m t).im = 0 ∧
    (cp (G.circle m t)).rootMultiplicity (G.leading m t) = 2
  exterior : ∀ t, t ∉ Icc l r → (G.leading m t).im = 0 ∧
    Leader (G.circle m t) (G.leading m t).re 0

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem signed_range (hne : G.corner m < 0) : ∃ l r, G.PairRange m l r := by
  have hk : 2 ≤ k := by have := hc.length; omega
  obtain ⟨l,hl⟩ := crossing (d := fun j => -G.slopes j) (i := G.lo) hk hne
    (fun j hj => neg_lt_neg (hc.strict ((hc.first j).lt_of_ne hj.symm)))
  obtain ⟨r,hr⟩ := crossing (d := G.slopes) (i := G.hi) hk hne
    (fun j hj => hc.strict ((hc.last j).lt_of_ne hj))
  have he (x : ℝ) : Branch.line G.slopes (-x) = Branch.line (fun j => -G.slopes j) x := by
    funext j
    simp [Branch.line]
  have hi (x : ℝ) : Branch.line G.slopes x = Branch.line (fun j => -G.slopes j) (-x) := by
    rw [← he,neg_neg]
  refine ⟨-l,r,neg_neg_of_pos hl.pos,hr.pos,?_,?_,?_⟩
  · intro t ht
    rw [hc.leading_sel]
    rcases lt_trichotomy t 0 with h|h|h
    · rw [hi]
      exact hl.inside _ (neg_pos.mpr h) (by linarith [ht.1])
    · rw [h,show Branch.line G.slopes 0 = fun _ => 0 by funext j; simp [Branch.line]]
      exact central_pair hk hne
    · exact hr.inside _ h ht.2
  · intro t ht
    rw [hc.polynomial_eq,hc.leading_sel]
    rcases ht with rfl|rfl
    · rw [he]
      exact hl.hit
    · exact hr.hit
  intro t ht
  have hx : (G.leading m t).im = 0 ∧
      (cp (G.circle m t)).rootMultiplicity (G.leading m t) = 1 := by
    rw [hc.polynomial_eq,hc.leading_sel]
    rcases not_and_or.mp ht with h|h
    · rw [hi]
      exact hl.outside _ (by linarith)
    exact hr.outside _ (not_le.mp h)
  exact ⟨hx.1,hc.real_leader hx.1 hx.2⟩

theorem assemble (hne : G.corner m < 0 → ∃ l r, G.PairRange m l r ∧
    ∃ W, G.OnePair m W ∧ W.l = l ∧ W.r = r) : G.Roots m := by
  refine ⟨fun t => ⟨hc.above_sel t,hc.rightmost_sel t,hc.polynomial t⟩,
    hc.positive_leader,fun hn => ?_⟩
  obtain ⟨l,r,hr,W,hw,rfl,rfl⟩ := hne hn
  refine ⟨W,hw,fun t => ⟨fun ht => ?_,fun ht => ?_,hr.exterior t⟩⟩
  · have h := hr.between t ht
    exact ⟨h,(hc.counts h).1,(hc.counts h).2,hc.strict_below t⟩
  · obtain ⟨hi,hm⟩ := hr.ends t ht
    exact ⟨hi,hm,hc.strict_real hi⟩
end Chain

end Graded
end ReturnLaws
