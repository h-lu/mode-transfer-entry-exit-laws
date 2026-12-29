module

public import Statement
public import Proofs.ReturnRatio
public import Proofs.MiddleScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Converting the absolute matching error under a quantitative cost bound -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

variable {A B E : ℝ} {f : Fin m → ℝ}

theorem absorb_slack (he : 0 < e) (ha : A ≠ 0) (ht : costReal e A ≤ ξ/2)
    (hs : slack (ξ/2) e ≤ e) : slack ξ e ≤ e*|A| := by
  have hl : slack (ξ/2) e ≤ |A| := by
    unfold costReal at ht
    rw [slack,← Real.exp_log (abs_pos.mpr ha),Real.exp_le_exp,div_le_iff₀ he]
    linarith
  have hh : slack ξ e = slack (ξ/2) e * slack (ξ/2) e := by
    unfold slack; rw [← Real.exp_add]; congr 1; ring
  exact hh.trans_le (mul_le_mul hs hl (slack_pos ..).le he.le)

theorem relative_amp (he : 0 < e) (hc : 0 < C) (ha : A ≠ 0) (ht : costReal e A ≤ ξ/2)
    (hs : slack (ξ/2) e ≤ e) (hC : 2*C*e ≤ 1/2) (hb : |B-A| ≤ C*(e*|A|+slack ξ e)) :
    B ≠ 0 ∧ sgn B = sgn A ∧ |costReal e B-costReal e A| ≤ e*(4*C*e) := by
  apply ratio_cost he ha
  have hh : |B-A| ≤ (2*C*e)*|A| := by
    apply hb.trans
    linarith only [mul_le_mul_of_nonneg_left (absorb_slack he ha ht hs) hc.le]
  rw [show 4*C*e = 2*(2*C*e) by ring]
  exact ratio_pos ha hC hh

theorem carried_cost (h : P.prefactor δ E f ≠ 0) :
    costReal e (P.product δ E f t) = costReal e (P.prefactor δ E f) -
      (P.pivot δ e t - P.action e t) := by
  have hc := P.carry_strict δ t
  change costReal e (P.prefactor δ E f * P.carry δ t) = _
  rw [costReal,costReal,abs_mul,abs_of_pos hc,Real.log_mul (abs_ne_zero.mpr h) hc.ne',
    carry,Real.log_exp,pivot]
  ring

theorem Ramp.initial_cost (h : P.Ramp δ e M) (ht : t ∈ Icc P.u P.v) (hm : M*e ≤ η)
    (hk : P.product δ E f t ≠ 0) (hv : |e*Real.log (|P.product δ E f t|)| < η) :
    P.prefactor δ E f ≠ 0 ∧ |costReal e (P.prefactor δ E f)| ≤ 2*η := by
  have hp : P.prefactor δ E f ≠ 0 := left_ne_zero_of_mul hk
  have he : |costReal e (P.product δ E f t)| ≤ η := by
    rw [costReal,neg_mul,abs_neg]; exact hv.le
  rw [carried_cost hp] at he
  have hh := (h.change _ ht).trans hm
  exact ⟨hp,abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,(abs_le.mp hh).1],
    by linarith only [(abs_le.mp he).2,(abs_le.mp hh).2]⟩⟩

theorem Match.at_root (h : P.Match X δ e χ E C ξ)
    (he : 0 < e) (hc : 0 < C) (hs : slack (ξ/2) e ≤ e) (hC : 2*C*e ≤ 1/2)
    (ha : P.prefactor δ E (P.factor X δ e) ≠ 0)
    (ht : costReal e (P.prefactor δ E (P.factor X δ e)) ≤ ξ/2) :
    let A := P.prefactor δ E (P.factor X δ e)
    P.amp δ e χ ≠ 0 ∧ sgn (P.amp δ e χ) = sgn A ∧
    |costReal e (P.amp δ e χ)-costReal e A| ≤ e*(4*C*e) := by
  have hv := h.2
  rw [K,product_u] at hv
  exact relative_amp he hc ha ht hs hC hv

end Passage
end ReturnLaws
