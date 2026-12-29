module

public import Statement
public import Proofs.ChainPencil
public import Proofs.BranchHalf

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Identification of the two choices of root in the signed-chain statement -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

def slopes (G : Graded n k 0) (i : Fin k) := G.slope i G.c

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem first (j : Fin k) : G.lo ≤ j := Fin.le_def.mpr (by rw [hc.lo]; omega)
theorem last (j : Fin k) : j ≤ G.hi := Fin.le_def.mpr (by have := hc.hi; omega)

theorem envelope_bound (t : ℝ) (j : Fin k) : t * G.slopes j ≤ G.envelope t := by
  rcases le_total 0 t with ht|ht
  · exact (mul_le_mul_of_nonneg_left (hc.strict.monotone (hc.last j)) ht).trans
      (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_left (hc.strict.monotone (hc.first j)) ht).trans
    (le_max_left _ _)

theorem above_sel (t : ℝ) :
    G.Above m t (G.positive m t) ∧ ∀ w, G.Above m t w → w = G.positive m t := by
  have ha := abs_pos.mpr hc.corner_ne
  obtain ⟨x,hx,he⟩ := Branch.above G.dim_pos (Branch.line G.slopes t) ha
  have hab : G.Above m t x := ⟨max_lt (hx G.lo) (hx G.hi),he⟩
  have hp : G.Above m t (G.positive m t) := Classical.epsilon_spec ⟨x,hab⟩
  have hu (w) (hw : G.Above m t w) :
      selected (Branch.line G.slopes t) (Complex.ofReal |G.corner m|) = w :=
    eq_above (d := Branch.line G.slopes t) G.dim_pos ha (fun j => (hc.envelope_bound t j).trans_lt hw.1) hw.2
  exact ⟨hp,fun w hw => Complex.ofReal_injective ((hu w hw).symm.trans (hu _ hp))⟩

theorem positive_sel (t : ℝ) :
    (G.positive m t:ℂ) = selected (Branch.line G.slopes t) (Complex.ofReal |G.corner m|) := by
  have hp := (hc.above_sel t).1
  exact (eq_above (d := Branch.line G.slopes t) G.dim_pos (abs_pos.mpr hc.corner_ne)
    (fun j => (hc.envelope_bound t j).trans_lt hp.1) hp.2).symm

theorem rightmost_sel (t : ℝ) :
    G.Rightmost m t (G.leading m t) ∧ ∀ w, G.Rightmost m t w → w = G.leading m t := by
  have he := selection G.dim_pos (Branch.line G.slopes t) (G.corner m)
  have h : G.Rightmost m t (G.leading m t) :=
    Classical.epsilon_spec ⟨_,he.2 rfl,he.1.root,he.1.upper⟩
  have hu (w) (hw : G.Rightmost m t w) : Upper (Branch.line G.slopes t) (G.corner m) w :=
    ⟨⟨hw.2.1,hw.2.2⟩,fun _ => hw.1⟩
  exact ⟨h,fun w hw => (hu w hw).unique (hu _ h) G.dim_pos (Complex.ofReal_ne_zero.mpr hc.corner_ne)⟩

theorem leading_sel (t : ℝ) :
    G.leading m t = selected (Branch.line G.slopes t) (G.corner m) := by
  have he := selection G.dim_pos (Branch.line G.slopes t) (G.corner m)
  exact ((hc.rightmost_sel t).2 _ ⟨he.2 rfl,he.1.root,he.1.upper⟩).symm
end Chain

end Graded
end ReturnLaws
