module

public import Statement
public import Proofs.CornerScaling
public import Proofs.PoleAdjacent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The logarithm and strict positivity of the exact C₊ in the statement -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

def adjacentTerm (G : Graded n k 0) (i j : Fin k) :=
  if i.val+1=j.val then (G.afterGap i/G.beforeGap j)^((j.val:ℝ)/k-1/2) else 1

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem adjacent_pos (he : i.val+1 = j.val) :
    0 < G.afterGap i ∧ 0 < G.beforeGap j := by
  have hi := hc.hi
  have hl := hc.lo
  exact ⟨hc.after_positive i (fun h => by subst i; omega),
    hc.before_positive j (fun h => by subst j; omega)⟩

theorem term_positive (i j : Fin k) : 0 < G.adjacentTerm i j := by
  unfold adjacentTerm
  split
  · rename_i he
    exact Real.rpow_pos_of_pos (div_pos (hc.adjacent_pos he).1 (hc.adjacent_pos he).2) _
  exact one_pos

theorem cplus_positive : 0 < G.Cplus m :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hc.corner_ne) _)
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hc.term_positive i j)

theorem term_log (i j : Fin k) :
    Real.log (G.adjacentTerm i j) = if i.val+1=j.val then
      Pole.power (-1) i * Real.log (G.afterGap i) - Pole.power 1 j * Real.log (G.beforeGap j) else 0 := by
  unfold adjacentTerm
  split
  · rename_i he
    obtain ⟨hi,hj⟩ := hc.adjacent_pos he
    rw [Real.log_rpow (div_pos hi hj),Real.log_div hi.ne' hj.ne',mul_sub,
      ← (adjacent_exponents he).1,← (adjacent_exponents he).2]
  exact Real.log_one

theorem cplus_log :
    Real.log (G.Cplus m) = (1 - 1/(k:ℝ))*Real.log (G.corner m) +
      (Pole.profile (-1) G.afterGap G.hi 0 - Pole.profile 1 G.beforeGap G.lo 0) := by
  have hp := abs_pos.mpr hc.corner_ne
  have hi (i : Fin k) := Finset.prod_pos (s := Finset.univ) (f := G.adjacentTerm i)
    (fun j _ => hc.term_positive i j)
  change Real.log (|G.corner m|^(1 - 1/(k:ℝ)) * ∏ i, ∏ j, G.adjacentTerm i j) = _
  rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne'
    (Finset.prod_pos (fun i _ => hi i)).ne',Real.log_rpow hp,Real.log_abs,
    Real.log_prod (fun i _ => (hi i).ne'),profile_zero,profile_zero]
  congr 1
  rw [← adjacent_sum hc.lo hc.hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_prod (fun j _ => (hc.term_positive i j).ne')]
  exact Finset.sum_congr rfl fun j _ => hc.term_log i j

theorem endpoint_identity (hs : s < 0) (ht : 0 < t)
    (hl : Leader (F s) (absc (F s)) 0) (hr : Leader (F t) (absc (F t)) 0) :
    G.rightValue m t - G.leftValue m s - Real.log (G.Cplus m) =
      (Pole.profile (-1) G.afterGap G.hi (G.smallGap m t) - Pole.profile (-1) G.afterGap G.hi 0) -
      (Pole.profile 1 G.beforeGap G.lo (G.smallGap m s) - Pole.profile 1 G.beforeGap G.lo 0) := by
  rw [hc.after_value ht hr,hc.before_value hs hl,hc.cplus_log]
  ring

end Chain

end Graded
end ReturnLaws
