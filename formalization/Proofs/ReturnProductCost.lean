module

public import Statement
public import Proofs.ReturnNearMark

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Perturbing the signed product and the exact nonlinear residual at once -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

variable {tol dErr E : ℝ}

def ratioBound (m : ℕ) (C : ℝ) := 4*C+2*m

theorem ratioBound_pos (m : ℕ) (hc : 0 < C) : 0 < ratioBound m C := by
  unfold ratioBound; positivity

structure Calibrated (P : Passage n d m) (X : ℝ → ℝ) (γ δ e χ M η tol E C ξ dErr : ℝ) : Prop
    extends P.Bracket γ δ e M η tol where
  positive : 0 < C
  slack : Passage.slack (ξ/2) e ≤ e
  incident : P.Match X δ e χ E C ξ
  margin : 4*η ≤ ξ
  exact : 2*C*e ≤ 1/2
  error : dErr ∈ Icc 0 (1/2)
  paid : ratioBound m C * (e+dErr) ≤ 1
  nonzero : P.K X δ e E P.b ≠ 0
  size : |e * Real.log (|P.K X δ e E P.b|)| < η

namespace Calibrated
variable (h : P.Calibrated X γ δ e χ M η tol E C ξ dErr)
include h

theorem reference :
    P.prefactor δ E (P.factor X δ e) ≠ 0 ∧
    |costReal e (P.prefactor δ E (P.factor X δ e))| ≤ 2*η :=
  h.ramp.initial_cost h.side.b_mem h.small h.nonzero h.size

theorem amplitude :
    let A := P.prefactor δ E (P.factor X δ e)
    P.amp δ e χ ≠ 0 ∧ sgn (P.amp δ e χ) = sgn A ∧
      |costReal e (P.amp δ e χ)-costReal e A| ≤ e*(4*C*e) :=
  h.incident.at_root h.ramp.step h.positive h.slack h.exact h.reference.1
    (le_trans (le_abs_self _) (h.reference.2.trans (by linarith only [h.margin])))

theorem total :
    e*(m*(2*dErr))+e*(4*C*e) ≤ ratioBound m C*(e*(e+dErr)) := by
  have he := h.ramp.step
  have hc := h.positive
  have hd := h.error.1
  unfold ratioBound
  linarith only [show 0 ≤ m*e^2 from by positivity,show 0 ≤ C*e*dErr from by positivity]

theorem budget : e*(m*(2*dErr))+e*(4*C*e) ≤ e :=
  h.total.trans ((mul_left_comm ..).trans_le (mul_le_of_le_one_right h.ramp.step.le h.paid))

theorem small_cost {z : ℝ}
    (hz : |z-costReal e (P.prefactor δ E (P.factor X δ e))| ≤ e) :
    |z| ≤ 3*η := by
  have hh := abs_sub_le z (costReal e (P.prefactor δ E (P.factor X δ e))) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans ((add_le_add hz h.reference.2).trans (by linarith only [h.eps]))

theorem exact_root :
    ∃ p, P.Mark δ e (costReal e (P.amp δ e χ)) p ∧ |p-P.b| < tol := by
  have hd := h.error.1
  have he := h.ramp.step
  apply h.root
  apply h.small_cost
  exact h.amplitude.2.2.trans ((le_add_of_nonneg_left (by positivity)).trans h.budget)

theorem perturb {g : Fin m → ℝ} (hg : ∀ j, |g j-P.factor X δ e j| ≤ dErr*|P.factor X δ e j|) :
    let B := P.prefactor δ E g
    B ≠ 0 ∧ sgn B = sgn (P.amp δ e χ) ∧
      |costReal e B-costReal e (P.amp δ e χ)| ≤ ratioBound m C*(e*(e+dErr)) ∧
      ∃ s, P.Mark δ e (costReal e B) s ∧ |s-P.b| < tol := by
  obtain ⟨h₀,h₁,h₂⟩ := prefactor_ratio h.ramp.step h.reference.1 h.error.2 hg
  refine ⟨h₀,h₁.trans h.amplitude.2.1.symm,?_,?_⟩
  · have hv := h.amplitude.2.2
    rw [abs_sub_comm] at hv
    exact (abs_sub_le ..).trans ((add_le_add h₂ hv).trans h.total)
  have he := h.ramp.step
  have hc := h.positive
  exact h.root (h.small_cost (h₂.trans ((le_add_of_nonneg_right (by positivity)).trans h.budget)))

end Calibrated

end Passage
end ReturnLaws
