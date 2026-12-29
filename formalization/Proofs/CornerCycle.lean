module

public import Statement
public import Proofs.SignedVector
public import Proofs.PoleVector

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A single cyclic row rule and its dual, including the signed closing edge -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Pole

def edge (G : Graded n k 0) (m : ℕ) (i : Fin k) : ℝ :=
  if i = G.hi then G.corner m else 1

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem edge_ne (i : Fin k) : G.edge m i ≠ 0 := by
  unfold edge
  split
  · exact hc.corner_ne
  exact one_ne_zero

theorem close_cycle : finRotate k G.hi = G.lo := by
  apply Fin.ext
  rw [hc.lo]
  exact (rotate_val G.hi).resolve_left fun he =>
    (finRotate k G.hi).isLt.ne (he.trans hc.hi)

theorem cycle_row (t : ℝ) (i : Fin k) (V : Vec k) :
    coordinate i (G.circle m t V) =
      t * G.slopes i * coordinate i V + G.edge m i * coordinate (finRotate k i) V := by
  by_cases hi : i = G.hi
  · subst i; rw [hc.last_row,hc.close_cycle,edge,ite_eq_left rfl]
  have hu : i.val + 1 < k := by
    have hh := hc.hi
    have hl := (hc.last i).lt_of_ne hi
    rw [Fin.lt_def] at hl
    omega
  let j : Fin k := ⟨i.val+1,hu⟩
  rw [rotate_step (i := i) (j := j) rfl,edge,ite_eq_right hi,one_mul]
  exact hc.next_row t V rfl

theorem cycle_column (t : ℝ) (i : Fin k) :
    G.circle m t (axis (finRotate k i)) = (t * G.slopes (finRotate k i)) • axis (finRotate k i) +
      G.edge m i • axis i := by
  ext j
  change coordinate j (G.circle m t (axis (finRotate k i))) =
    coordinate j ((t * G.slopes (finRotate k i)) • axis (finRotate k i) + G.edge m i • axis i)
  rw [hc.cycle_row,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    coord_axis,coord_axis,coord_axis]
  simp only [Equiv.apply_eq_iff_eq]
  congr 1
  · split
    · subst j; rfl
    simp
  split
  · subst j; rfl
  simp

theorem eigen_cycle {V : Vec k} (hv : G.circle m t V = l • V) (i) :
    G.edge m i * coordinate (finRotate k i) V =
      (l - t * G.slopes i) * coordinate i V := by
  have hh := hc.cycle_row t i V
  rw [hv,map_smul,smul_eq_mul] at hh
  linear_combination -hh

theorem dual_cycle {L : Row k} (hl : L.comp (G.circle m t) = l • L) (i) :
    G.edge m i * L (axis i) =
      (l - t * G.slopes (finRotate k i)) * L (axis (finRotate k i)) := by
  have hh := DFunLike.congr_fun hl (axis (finRotate k i))
  rw [ContinuousLinearMap.comp_apply,hc.cycle_column,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_apply,smul_eq_mul] at hh
  linear_combination hh

end Chain

end Graded
end ReturnLaws
