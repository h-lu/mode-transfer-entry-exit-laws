module

public import Statement
public import Proofs.PoleMultiplicity
public import Proofs.BranchDominance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Location of a real leader and the sign of its reciprocal sum -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Pole

theorem res_real {d : Fin k → ℝ} (x t : ℝ) :
    res (gap d x t) = (balance (Branch.line d t) x : ℂ) := by
  unfold res gap balance Branch.line
  push_cast
  rfl

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem leader_side (hn : G.corner m < 0) (hl : Leader (G.circle m t) l 0)
    (ht : ∀ j, j ≠ i → t * G.slopes j < t * G.slopes i) :
    l < t * G.slopes i ∧ (∀ j, j ≠ i → t * G.slopes j < l) ∧
    (res (gap G.slopes l t)).re < 0 := by
  let d := Branch.line G.slopes t
  obtain ⟨c,hc'⟩ := exists_valley (d := d) (i := i) (by have := hc.length; omega) ht
  have hp : Top d (G.corner m) l := by
    rw [← hc.at_leader hl,hc.leading_sel]
    exact top G.dim_pos _ _
  have hx : c ≤ l := hp.critical_le G.dim_pos hc'.critical
  have hu : l < d i := by
    by_contra! he
    have ha : value d l = G.corner m := by
      apply Complex.ofReal_injective
      rw [← real_value,hp.root]
    apply hn.not_ge
    rw [← ha]
    apply Finset.prod_nonneg
    intro j _
    by_cases hj : j = i
    · subst j; exact sub_nonneg.mpr he
    exact sub_nonneg.mpr ((hc'.lower _ hj).le.trans hx)
  refine ⟨hu,fun j hj => (hc'.lower j hj).trans_le hx,?_⟩
  rw [res_real,Complex.ofReal_re]
  have hb : balance d l ≤ 0 := by
    rw [balance,← Finset.add_sum_erase _ _ (Finset.mem_univ i),← neg_sub (d i) l,inv_neg]
    exact (add_le_add_right (hc'.budget hx hu) _).trans (neg_add_cancel _).le
  apply lt_of_le_of_ne hb
  intro he
  apply hc.leader_res hl
  rw [res_real,show balance (Branch.line G.slopes t) l = 0 from he,Complex.ofReal_zero]

theorem left_pole (ht : t < 0) (j : Fin k) (hj : j ≠ G.lo) :
    t * G.slopes j < t * G.slopes G.lo :=
  mul_lt_mul_of_neg_left (hc.strict ((hc.first j).lt_of_ne hj.symm)) ht

theorem right_pole (ht : 0 < t) (j : Fin k) (hj : j ≠ G.hi) :
    t * G.slopes j < t * G.slopes G.hi :=
  mul_lt_mul_of_pos_left (hc.strict ((hc.last j).lt_of_ne hj)) ht

end Chain

end Graded
end ReturnLaws
