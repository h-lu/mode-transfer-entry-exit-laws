module

public import Statement
public import Proofs.SignedTurns
public import Proofs.DuoTurns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The signed chain realizes the prescribed window, including its two simple turns -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem one_pair (hr : G.PairRange m l r) : ∃ W, G.OnePair m W ∧ W.l = l ∧ W.r = r := by
  let Q := fun t => PairCuts.discriminant (G.circle m t)
  have hlr := hr.left.trans hr.right
  have hv (t) (ht : t ∈ Icc l r) : Q t = -4 * (G.leading m t).im^2 :=
    (hc.twin hr ht).disc hc.length (hc.observes t)
  have hz (t) (ht : t = l ∨ t = r) : Q t = 0 ∧ deriv Q t ≠ 0 := by
    have hu : t ∈ Icc l r := by
      rcases ht with rfl|rfl
      · exact left_mem_Icc.mpr hlr.le
      exact right_mem_Icc.mpr hlr.le
    have hi := (hr.ends t ht).1
    exact ⟨by rw [hv t hu,hi]; ring,hc.transverse (hc.twin hr hu) hi⟩
  have hn (t) (ht : t ∈ Ioo l r) : Q t < 0 := by
    rw [hv t (Ioo_subset_Icc_self ht)]
    exact mul_neg_of_neg_of_pos (by norm_num) (pow_pos (hr.between t ht) _)
  obtain ⟨hl,hL⟩ := hz _ (.inl rfl)
  obtain ⟨hu,hR⟩ := hz _ (.inr rfl)
  obtain ⟨x,y,hq,hp⟩ := Duo.turns (p := coordinate G.lo) (G.circle_cd m) hlr hl hu hL hR
    hn (fun _ ht => hc.in_pair hr ht)
  let C : PairCuts k := ⟨x,l,r,y,fun _ => coordinate G.lo⟩
  have hC : C.Isolated (G.circle m) :=
    ⟨⟨univ,isOpen_univ,subset_univ _,contDiffOn_const⟩,hq,hp⟩
  obtain ⟨W,he,hW⟩ := Duo.lift_one (G.circle_cd m) hC
  have ha : Window.Arrangement (G.circle m) [W] := by
    refine ⟨by simp,by simpa using hW,?_⟩
    intro t ht
    have hm := ht W (by simp)
    rw [he] at hm
    rw [hc.absc_eq]
    exact (hr.exterior t hm).2
  refine ⟨W,⟨ha,?_,?_,?_⟩,?_,?_⟩ <;> rw [he]
  · exact hr.left
  · exact hr.right
  · exact eqOn_refl _ _

theorem all_roots : G.Roots m := by
  apply hc.assemble
  intro hn
  obtain ⟨l,r,hr⟩ := hc.signed_range hn
  exact ⟨l,r,hr,hc.one_pair hr⟩

end Chain

end Graded
end ReturnLaws
