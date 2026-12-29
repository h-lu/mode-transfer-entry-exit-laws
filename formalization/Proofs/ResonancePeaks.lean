module

public import Statement
public import Proofs.ResonanceCross
public import Proofs.SignedAway
public import Proofs.SignedAngle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Positive and negative extrema of the actual oscillating multiplier -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Window
variable {ws : List (Window k)} {W : Window k} {C : ℝ} {P : ℝ → Line k}
local notation "F" => G.current k m (chainOrder k m)

theorem peaks (hn : G.corner m < 0) (hw : G.OnePair m W) :
    Resonant.Peaks (G.oscillation m [W]) := by
  obtain ⟨hp,ht,r,hr,hh⟩ := hc.phase_law hn hw
  have he : G.oscillation m [W] =
      fun e => 2 * Real.cos (G.angle m W e/(chainScale k m e).η) := by
    funext e
    simp [Graded.oscillation,Window.oscillation,angle,cosine]
  rw [he]
  apply Resonant.peaks_of_divergence
  · simpa only [div_eq_mul_inv,Pi.inv_apply] using
      ht.pos_mul_atTop hp hc.speed_limit.inv_tendsto_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT hr] with e he
  have ha : ContinuousAt (G.angle m W) e :=
    hh.continuousAt (isOpen_Ioo.mem_nhds he)
  have hα : 0 < e ^ exponent k m := Real.rpow_pos_of_pos he.1 _
  have h₀ : ContinuousAt (fun t : ℝ => t ^ exponent k m) e :=
    continuousAt_id.rpow_const (Or.inl he.1.ne')
  exact ha.div (continuousAt_id.div (h₀.pow 2) (pow_pos hα 2).ne')
    (div_pos he.1 (pow_pos hα _)).ne'

end Chain

end Graded
end ReturnLaws
