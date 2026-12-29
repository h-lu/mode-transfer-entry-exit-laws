module

public import Statement
public import Proofs.TurningAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smoothness of the computed phase at the limiting matrix -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def phaseAt (W : Window n) (F : ℝ → ℝ → Op n) (p : Param) :=
  W.phase (F p.1) p.2

namespace Family
variable (h : W.Family F)
include h

theorem phase_cd : ContDiffAt ℝ ∞ (W.phaseAt F) 0 := by
  obtain ⟨P⟩ := h.profile
  exact P.phase

theorem phase_zero : W.phaseAt F 0 = theta (fun t => W.disc (F 0) t / 4) W.a W.b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.span.le]
  intro t ht
  change Real.sqrt (max (-(W.Q (F 0) 0 t)) 0) = _
  rw [h.Q_limit ht]

end Family

end Window
end ReturnLaws
