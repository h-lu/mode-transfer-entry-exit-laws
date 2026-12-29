module

public import Statement
public import Proofs.CornerLine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The two boundary amplitudes, independent of the unit-line gauge -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

def realGaps (G : Graded n k 0) (m : ℕ) (t : ℝ) :=
  gap G.slopes (absc (G.circle m t)) t

def leftValue (G : Graded n k 0) (m : ℕ) (t : ℝ) :=
  G.logFactor m t - Real.log ‖mass (G.realGaps m t) G.lo‖

def rightValue (G : Graded n k 0) (m : ℕ) (t : ℝ) :=
  G.logFactor m t + Real.log (G.corner m) - Real.log ‖G.realGaps m t G.hi‖

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem dual_head (hl : Leader (F t) (absc (F t)) 0) (hu : UnitLine (F t) (absc (F t)) (P t).r (P t).l) :
    (P t).l (axis G.lo) ≠ 0 := by
  have hz : mass (gap G.slopes (absc (F t)) t) G.lo ≠ 0 :=
    div_ne_zero (inv_ne_zero (hc.gap_ne hl.root _)) (hc.leader_res hl)
  rw [hc.unit_mass hl hu] at hz
  exact left_ne_zero_of_mul (Complex.ofReal_ne_zero.mp hz)

theorem left_value (hl : Leader (F t) (absc (F t)) 0) (hu : UnitLine (F t) (absc (F t)) (P t).r (P t).l) :
    Real.log ((P t).l (axis G.lo)) + G.linePrimitive m P t = -G.leftValue m t := by
  rw [linePrimitive,leftValue,realGaps,hc.unit_mass hl hu,Complex.norm_real,
    Real.norm_eq_abs,Real.log_abs,Real.log_mul (hc.dual_head hl hu) (hc.head_ne hu)]
  ring

theorem right_value (hl : Leader (F t) (absc (F t)) 0) (hu : UnitLine (F t) (absc (F t)) (P t).r (P t).l) :
    Real.log (coordinate G.hi (P t).r) - G.linePrimitive m P t = G.rightValue m t := by
  have hn := hc.gap_ne hl.root G.hi
  rw [gap,← Complex.ofReal_sub] at hn
  have he := congrArg Real.log (hc.vector_identity hu)
  rw [Real.log_mul (Complex.ofReal_ne_zero.mp hn) (hc.tail_ne hu),
    Real.log_mul hc.corner_ne (hc.head_ne hu)] at he
  rw [linePrimitive,rightValue,realGaps,gap,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Real.log_abs]
  linear_combination he

end Chain

end Graded
end ReturnLaws
