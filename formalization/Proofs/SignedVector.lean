module

public import Statement
public import Proofs.SignedObservation
public import Proofs.LeaderAxis

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The extreme entries of the companion eigenline -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

variable {V : Vec k} {w₀ : Row k}

theorem last_row (t : ℝ) (V : Vec k) :
    coordinate G.hi (G.circle m t V) =
      t*G.slopes G.hi * coordinate G.hi V + G.corner m * coordinate G.lo V := by
  change G.circle m t V G.hi = t*G.slopes G.hi * V G.hi + G.corner m * V G.lo
  rw [mat_apply,Matrix.mulVec,dotProduct]
  have he (j : Fin k) : G.hi.val+1 ≠ j.val := by rw [hc.hi]; omega
  simp [hc.circle_entry,he,add_mul,Finset.sum_add_distrib,ite_mul]

theorem head_ne (hu : UnitLine (G.circle m t) l V w₀) : coordinate G.lo V ≠ 0 := by
  intro he
  have hv := hc.observes t V (by
    intro j
    have hh : (G.circle m t ^ j) V = (l^j) • V := by
      induction j with
      | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_smul]
      | succ j ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hu.1.1,smul_smul,pow_succ]
    rw [hh,map_smul,he,smul_zero])
  simpa [hv] using hu.2

theorem vector_identity (hu : UnitLine (G.circle m t) l V w₀) :
    (l-t*G.slopes G.hi) * coordinate G.hi V = G.corner m * coordinate G.lo V := by
  have he := hc.last_row t V
  rw [hu.1.1,map_smul,smul_eq_mul] at he
  rw [sub_mul,he,add_sub_cancel_left]

theorem tail_ne (hu : UnitLine (G.circle m t) l V w₀) : coordinate G.hi V ≠ 0 := by
  have he := hc.vector_identity hu
  intro hz
  rw [hz,mul_zero] at he
  exact mul_ne_zero hc.corner_ne (hc.head_ne hu) he.symm

theorem difference (ht : 0 ≤ t) (hl : Leader (G.circle m t) l 0) :
    0 < (l-t*G.slopes G.hi)*G.corner m := by
  rcases lt_or_gt_of_ne hc.corner_ne with hn|hp
  · apply mul_pos_of_neg_of_neg _ hn
    apply sub_neg.mpr
    by_contra! he
    have hh := hl.root
    rw [hc.polynomial] at hh
    have hj : (∏ i, (l-t*G.slopes i)) = G.corner m := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_prod,Complex.ofReal_sub]
      exact sub_eq_zero.mp hh
    apply hn.not_ge
    rw [← hj]
    exact Finset.prod_nonneg fun i _ =>
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hc.strict.monotone (hc.last i)) ht).trans he)
  have h₀ := hc.positive_sel t
  rw [abs_of_pos hp] at h₀
  rw [← hl.absc_eq,hc.absc_eq,hc.leading_sel,← h₀,Complex.ofReal_re]
  exact mul_pos (sub_pos.mpr ((le_max_right _ _).trans_lt (hc.above_sel t).1.1)) hp

theorem aligned (ht : 0 ≤ t) (hl : Leader (G.circle m t) l 0)
    (hu : UnitLine (G.circle m t) l V w₀) :
    0 < coordinate G.lo V * coordinate G.hi V := by
  have hp := mul_pos (hc.difference ht hl) (sq_pos_of_ne_zero (hc.tail_ne hu))
  have he : 0 < G.corner m ^ 2 * (coordinate G.lo V * coordinate G.hi V) := by
    rw [show G.corner m ^ 2 * (coordinate G.lo V * coordinate G.hi V) =
      G.corner m * (G.corner m * coordinate G.lo V) * coordinate G.hi V by ring,
      ← hc.vector_identity hu]
    convert hp using 1
    ring
  exact pos_of_mul_pos_right he (sq_nonneg _)

end Chain

end Graded
end ReturnLaws
