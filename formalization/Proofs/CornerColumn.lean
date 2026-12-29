module

public import Statement
public import Proofs.CornerCycle
public import Proofs.WindowColumnCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Component recurrences for the complex column and its correction -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Pole Window

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem cycle_eval (t : ℝ) (J : Lift k) (z : ℂ) (i) :
    evalColumn ((G.circle m t).comp J) z i =
      ↑(t*G.slopes i)*evalColumn J z i + ↑(G.edge m i)*evalColumn J z (finRotate k i) := by
  simp only [evalColumn,ContinuousLinearMap.comp_apply,hc.cycle_row]
  push_cast
  ring

theorem cycle_correction (t : ℝ) (P J : Lift k) (z w : ℂ) (i) :
    correctionColumn ((G.circle m t).comp P) ((G.circle m t).comp J) z w i =
      ↑(t*G.slopes i)*correctionColumn P J z w i +
      ↑(G.edge m i)*correctionColumn P J z w (finRotate k i) := by
  simp only [correctionColumn,hc.cycle_eval,ContinuousLinearMap.comp_apply,hc.cycle_row]
  push_cast
  ring

variable {W : Window k}
local notation "F" => G.circle m
local notation "q₀" => W.waveNumber F
local notation "λ₀" => W.upperBranch F
local notation "P" => W.liftJet F t
local notation "J" => W.liftState F t

theorem vector_cycle (hf : W.Family (fun _ => F)) (ht : t ∈ Icc W.a W.b) (i) :
    ↑(G.edge m i) * W.headColumn F t (finRotate k i) =
      gap G.slopes (λ₀ t) t i * W.headColumn F t i := by
  have hh := hf.head_eigen ht i
  rw [hc.cycle_eval] at hh
  unfold gap headColumn at *
  linear_combination hh

theorem update_cycle (hf : W.Family (fun _ => F)) (ht : t ∈ Icc W.a W.b)
    (hn : q₀ t ≠ 0) (z : ℂ) (i) :
    ↑(G.edge m i) * correctionColumn P J (q₀ t) (W.update F t z) (finRotate k i) -
      gap G.slopes (λ₀ t) t i * correctionColumn P J (q₀ t) (W.update F t z) i =
      W.columnRate F t z i + ((W.traceJet F t:ℂ) + W.update F t z) * W.headColumn F t i := by
  have hh := hf.corrected ht (update_eq hn z) i
  rw [hc.cycle_correction] at hh
  unfold gap
  linear_combination hh

end Chain

end Graded
end ReturnLaws
