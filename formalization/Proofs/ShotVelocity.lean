module

public import Statement
public import Proofs.ShotDrive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Direction of the physical velocity at the radius -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem Axes.decompose (ha : S.Axes e d x) :
    e • deriv (S.y e d) x =
      (e*deriv (S.m e d) x) • S.D.P.unit e x + S.m e d x • S.D.turn e x +
      e • deriv (S.z e d) x := by
  have hy := (ha.col.differentiableAt.hasDerivAt.sub
    (ha.m_deriv.differentiableAt.hasDerivAt.fun_smul
      ha.line.direction.differentiableAt.hasDerivAt)).deriv
  have hz : deriv (S.z e d) x =
      deriv (S.y e d) x - (S.m e d x • deriv (S.D.P.unit e) x +
        deriv (S.m e d) x • S.D.P.unit e x) := hy
  rw [hz,turn,← ha.line.direction_eq]
  module

def radialBound (D : Feedback s) (K L C : ℝ) :=
  3 + K*colCost K C D.p + velocityCost D K L C

theorem radialBound_pos (D : Feedback s) (hk : 0 < K) (hl : 0 < L) (hc : 0 < C) :
    0 < radialBound D K L C := by
  have := velocity_pos D hk hl hc
  have := colCost_pos hk hc D.p
  unfold radialBound
  positivity

namespace Shape
variable (h : S.Shape e d x r K L C)
include h

theorem drift (ha : S.Axes e d x) (ht : S.D.Accurate e x η) (hm : S.m e d x ≤ η)
    (hl : |S.D.P.linearRate e x| ≤ η * S.m e d x^S.D.p) :
    |e * deriv (S.m e d) x - S.D.c * S.m e d x^(S.D.p+1)| ≤
      (2+K*colCost K C S.D.p)*η*S.m e d x^(S.D.p+1) := by
  have hp := h.m
  have hk := h.box.pos
  have hc := colCost_pos hk h.pos S.D.p
  have h₀ : |S.D.P.linearRate e x * S.m e d x| ≤ η * S.m e d x^(S.D.p+1) := by
    rw [abs_mul,abs_of_pos hp,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl hp.le
  have h₁ := h.col_error
  rw [pow_succ _ (S.D.p+1)] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    hm (by positivity)) (by positivity))
  have h₃ : |(S.D.projected e x - S.D.c)*S.m e d x^(S.D.p+1)| ≤ η*S.m e d x^(S.D.p+1) := by
    rw [abs_mul,abs_of_pos (pow_pos hp _)]
    exact mul_le_mul_of_nonneg_right ht.coeff (by positivity)
  rw [ha.m_eq]
  apply le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₂)) h₃).trans_eq (by ring)))
  congr 1
  ring

theorem vector (ha : S.Axes e d x) (ht : S.D.Accurate e x η) (hm : S.m e d x ≤ η)
    (hl : |S.D.P.linearRate e x| ≤ η * S.m e d x^S.D.p)
    (hv : ‖S.D.turn e x‖ ≤ η * S.m e d x^S.D.p)
    (hz : ‖e • deriv (S.z e d) x‖ ≤ velocityCost S.D K L C * η * S.m e d x^(S.D.p+1)) :
    ‖e • deriv (S.y e d) x - (S.D.c * S.m e d x^(S.D.p+1)) • S.D.P.unit e x‖ ≤
      radialBound S.D K L C * η * S.m e d x^(S.D.p+1) := by
  have h₁ : ‖(e * deriv (S.m e d) x - S.D.c * S.m e d x^(S.D.p+1)) • S.D.P.unit e x‖ ≤
      (2+K*colCost K C S.D.p)*η*S.m e d x^(S.D.p+1) := by
    rw [norm_smul,Real.norm_eq_abs,h.box.line.norm,mul_one]
    exact h.drift ha ht hm hl
  have h₂ : ‖S.m e d x • S.D.turn e x‖ ≤ η*S.m e d x^(S.D.p+1) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.m]
    exact (mul_le_mul_of_nonneg_left hv h.m.le).trans_eq (by ring)
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hz).trans_eq ?_))
  · rw [ha.decompose,sub_smul]
    congr 1
    abel
  unfold radialBound
  ring

end Shape
end Shot
end ReturnLaws
