module

public import Statement
public import Proofs.ResonanceEnvelope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Crossings of zero and of prescribed continuous levels -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

theorem Alternates.hits {A V : ℝ → ℝ} (h : Alternates k m A)
    (ha : Small fun e => ContinuousAt A e) (hv : Small fun e => ContinuousAt V e)
    (hs : Small fun e => |V e| ≤ Passage.slack (chainScale k m e).α e)
    {P : ℝ → Prop} (hp : Small P) :
    ∃ e, Decreasing e ∧ ∀ i, P (e i) ∧ A (e i) = V (e i) := by
  obtain ⟨c,hc,D,hd,hD⟩ := h
  refine hd.cross hc ha hv ?_ hp
  filter_upwards [hs,hD] with e he ht h
  obtain ⟨h₁,h₂⟩ := ht h
  have hn := he.trans_lt h₂
  rcases mul_pos_iff.mp h₁ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · rw [abs_of_pos h₃] at hn
    exact mul_pos (sub_pos.mpr ((le_abs_self _).trans_lt hn)) h₄
  rw [abs_of_neg h₃] at hn
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (neg_lt_neg_iff.mp ((neg_le_abs _).trans_lt hn))) h₄

theorem Alternates.zeros {A : ℝ → ℝ} (h : Alternates k m A)
    (ha : Small fun e => ContinuousAt A e) {P : ℝ → Prop} (hp : Small P) :
    ∃ e, Decreasing e ∧ ∀ i, P (e i) ∧ A (e i) = 0 :=
  h.hits (V := fun _ => 0) ha (Eventually.of_forall fun _ => continuousAt_const)
    (Eventually.of_forall fun _ => by rw [abs_zero]; exact (slack_pos ..).le) hp

theorem Alternates.target {A : ℝ → ℝ} (h : Alternates k m A)
    (ha : Small fun e => ContinuousAt A e) (ht : 0 ≤ t) {P : ℝ → Prop} (hp : Small P) :
    ∃ e, Decreasing e ∧ ∀ i, P (e i) ∧ A (e i) ≠ 0 ∧
      costReal (e i) (A (e i)) = t+(chainScale k m (e i)).α := by
  let V := fun e => Passage.slack (t+(chainScale k m e).α) e
  have hv : Small fun e => ContinuousAt V e := by
    filter_upwards [ScaleLimit.pos] with e he
    have hα : ContinuousAt (fun x : ℝ => x ^ exponent k m) e :=
      continuousAt_id.rpow_const (Or.inl he.ne')
    exact Real.continuous_exp.continuousAt.comp
      (((continuousAt_const (y := t)).add hα).neg.div continuousAt_id he.ne')
  have hs : Small fun e => |V e| ≤ Passage.slack (chainScale k m e).α e := by
    filter_upwards [ScaleLimit.pos] with e he
    rw [abs_of_pos (show 0 < V e from slack_pos ..)]
    exact slack_mono he (le_add_of_nonneg_left ht)
  obtain ⟨e,he,hu⟩ := h.hits ha hv hs hp
  refine ⟨e,he,fun i => ⟨(hu i).1,?_⟩⟩
  have h₀ := he.2.1 i
  rw [(hu i).2]
  have hj : 0 < V (e i) := slack_pos ..
  refine ⟨hj.ne',?_⟩
  rw [costReal,abs_of_pos hj]
  unfold V Passage.slack
  rw [Real.log_exp]
  field_simp

end Graded
end ReturnLaws
