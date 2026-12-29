module

public import Statement
public import Proofs.CornerPrimitive
public import Proofs.WindowLogGain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Cancellation of the fourth roots and extraction of the constant phase -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Pole Turning
variable {W : Window k}
local notation "F" => G.circle m
local notation "Q" => W.Q F 0
local notation "λ₀" => W.upperBranch F
local notation "q₀" => W.waveNumber F
local notation "J₁" => W.firstVariation F

namespace CornerPair
variable (hw : G.CornerPair m a b W)
include hw

theorem phase_base : W.phase F 0 = G.Jplus m * Real.sin (2*Real.pi/k) := by
  rw [← hw.chain.phase_integral hw.pair hw.negative]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hw.family.span.le]
  intro t ht
  have he : Q t = W.disc F t / 4 := hw.family.Q_limit ht
  simp only [he]

theorem gain_phase :
    ∃ C > 0, Small fun e =>
      Real.exp (W.fixedLogGain F e) =
        Real.exp (W.H F e) * (W.Q F e W.a / W.Q F e W.b)^(1/4:ℝ) ∧
      |W.fixedLogGain F e - (G.logFactor m W.b - G.logFactor m W.a)| ≤ C*e ∧
      |W.phase F e/e - (G.Jplus m * Real.sin (2*Real.pi/k)/e +
        Real.pi * (1 - 1/(k:ℝ)))| ≤ C*e := by
  obtain ⟨C,hC,he⟩ := hw.family.gain_error
  have hh := hw.variation_value
  have hc : (∫ t in W.a..W.b, J₁ t).re + W.cutLog F 0 =
      G.logFactor m W.b - G.logFactor m W.a := by
    rw [hh.1,Window.cutLog]
    ring
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hw.family.positive_cuts.filter_mono nhdsWithin_le_nhds] with e hu hp
  rw [hc,hh.2,hw.phase_base] at hu
  exact ⟨Window.exp_gain hp.1 hp.2,hu⟩

end CornerPair

end Graded
end ReturnLaws
