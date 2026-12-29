module

public import Statement
public import Proofs.CornerEndpoints
public import Proofs.PoleProfile
public import Proofs.SignedTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Endpoint logarithms in terms of the displacement of the leading root -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

def beforeGap (G : Graded n k 0) (i : Fin k) := G.slopes i - G.slopes G.lo
def afterGap (G : Graded n k 0) (i : Fin k) := G.slopes G.hi - G.slopes i
def smallGap (G : Graded n k 0) (m : ℕ) (t : ℝ) :=
  (absc (G.circle m t) - G.envelope t) / |t|

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem before_positive (j : Fin k) (hj : j ≠ G.lo) : 0 < G.beforeGap j :=
  sub_pos.mpr (hc.strict ((hc.first j).lt_of_ne hj.symm))

theorem after_positive (j : Fin k) (hj : j ≠ G.hi) : 0 < G.afterGap j :=
  sub_pos.mpr (hc.strict ((hc.last j).lt_of_ne hj))

theorem before_scaled (ht : t < 0) (j : Fin k) :
    G.realGaps m t j = ↑(|t| * (G.smallGap m t + G.beforeGap j)) := by
  have he : G.envelope t = t * G.slopes G.lo :=
    max_eq_left (mul_le_mul_of_nonpos_left hc.extreme ht.le)
  rw [realGaps,gap,← Complex.ofReal_sub,smallGap,beforeGap,he,mul_add,
    mul_div_cancel₀ _ (abs_pos.mpr ht.ne).ne',abs_of_neg ht]
  congr 1
  ring

theorem after_scaled (ht : 0 < t) (j : Fin k) :
    G.realGaps m t j = ↑(|t| * (G.smallGap m t + G.afterGap j)) := by
  have he : G.envelope t = t * G.slopes G.hi :=
    max_eq_right (mul_le_mul_of_nonneg_left hc.extreme ht.le)
  rw [realGaps,gap,← Complex.ofReal_sub,smallGap,afterGap,he,mul_add,
    mul_div_cancel₀ _ (abs_pos.mpr ht.ne').ne',abs_of_pos ht]
  congr 1
  ring

theorem before_value (ht : t < 0) (hl : Leader (F t) (absc (F t)) 0) :
    G.leftValue m t = 1/(2*(k:ℝ)) * Real.log (G.corner m) +
      Pole.profile 1 G.beforeGap G.lo (G.smallGap m t) := by
  have hg := hc.gap_ne hl.root
  rw [leftValue,logFactor,realGaps,edge_left (hg _) (hc.leader_res hl)]
  exact scaled_weight (left_power hc.lo) (abs_pos.mpr ht.ne).ne' hg
    (hc.gap_product hl.root) (by simpa [beforeGap,realGaps] using hc.before_scaled ht G.lo)
    (fun j _ => hc.before_scaled ht j)

theorem after_value (ht : 0 < t) (hl : Leader (F t) (absc (F t)) 0) :
    G.rightValue m t = Real.log (G.corner m) + ((-1)/(2*(k:ℝ)) * Real.log (G.corner m) +
      Pole.profile (-1) G.afterGap G.hi (G.smallGap m t)) := by
  have hg := hc.gap_ne hl.root
  rw [rightValue,logFactor,realGaps,edge_right (hg _) (hc.leader_res hl)]
  exact congrArg (Real.log (G.corner m) + ·) (scaled_weight (right_power hc.hi)
    (abs_pos.mpr ht.ne').ne' hg (hc.gap_product hl.root)
    (by simpa [afterGap,realGaps] using hc.after_scaled ht G.hi) (fun j _ => hc.after_scaled ht j))

end Chain

end Graded
end ReturnLaws
