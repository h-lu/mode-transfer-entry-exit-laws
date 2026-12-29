module

public import Statement
public import Proofs.CornerCompose
public import Proofs.CornerTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Absolute scalar comparison without any lower bound on the cosine -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window

theorem exp_log_error {B C A : ℝ} (hb : 0 < B) (hc : 0 < C)
    (he : |Real.log B - Real.log C| ≤ A*η) (hs : A*η ≤ 1) :
    |B - C| ≤ (2*C*A)*η := by
  have hx := (Real.abs_exp_sub_one_le (he.trans hs)).trans (mul_le_mul_of_nonneg_left he two_pos.le)
  have hl := mul_le_mul_of_nonneg_left hx (abs_nonneg C)
  rw [← abs_mul,Real.exp_sub,Real.exp_log hb,Real.exp_log hc,
    mul_sub,mul_div_cancel₀ _ hc.ne',mul_one] at hl
  exact hl.trans_eq (by rw [abs_of_pos hc]; ring)

theorem scalar_cos_error {B C A D : ℝ} (hb : 0 < B) (hc : 0 < C)
    (he : |Real.log B - Real.log C| ≤ A*η) (hs : A*η ≤ 1) (hd : |x-y| ≤ D*η) :
    |B*(2*Real.cos x) - 2*C*Real.cos y| ≤ (4*C*A + 2*C*D)*η := by
  have hu := exp_log_error hb hc he hs
  have hv := (Real.abs_cos_sub_cos_le x y).trans hd
  rw [show B*(2*Real.cos x) - 2*C*Real.cos y =
    (B-C)*(2*Real.cos x) + (2*C)*(Real.cos x-Real.cos y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (2*C),abs_of_pos (mul_pos two_pos hc)]
  have hz : |2*Real.cos x| ≤ 2 := by
    rw [abs_mul,abs_of_pos two_pos]
    exact mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _)
  exact (add_le_add (mul_le_mul hu hz (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul_of_nonneg_left hv (mul_pos two_pos hc).le)).trans_eq (by ring)

def ConstantEstimate (G : Graded n k 0) (m : ℕ) (a b h : ℝ) (ws : List (Window k)) (C : ℝ) :=
  Small fun e => ∀ u v, G.Ends a b h u v → ∀ P,
    G.Pieces (chainOrder k m) (chainScale k m e) ws u v P →
    let B := G.multiplier (chainOrder k m) (chainScale k m e) ws u v P
    0 < B → |B * G.oscillation m ws e - G.homogeneousValue m e| ≤ C * (chainScale k m e).η

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem eta_control (x : ℝ) :
    Small fun e => x * (chainScale k m e).η ≤ 1 := by
  have hd := (hc.eta_tends.mono_right nhdsWithin_le_nhds).const_mul x
  rw [mul_zero] at hd
  exact (hd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le

end Chain

end Graded
end ReturnLaws
