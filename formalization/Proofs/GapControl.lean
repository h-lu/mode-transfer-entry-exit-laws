module

public import Statement
public import Proofs.PassageExpansion
public import Proofs.StableForward

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Lyapunov bounds for every bounded-speed path in a compact set -/

set_option synthInstance.maxHeartbeats 180000
namespace Lyapunov
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {S : Set E} {A : E → Op n} {a b L C : ℝ}

theorem compact_control (hs : IsCompact S) (h : ∀ z ∈ S, Below (A z) 0)
    (hc : ∀ z ∈ S, ContDiffAt ℝ 1 A z) (L : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ (Z : ℝ → E) (a b : ℝ),
      MapsTo Z (Icc a b) S → (∀ t ∈ Icc a b, DifferentiableAt ℝ Z t ∧ ‖deriv Z t‖ ≤ L) →
      Control (A ∘ Z) a b M := by
  let φ := form ∘ A
  have hd (z) (hz : z ∈ S) : ContDiffAt ℝ 1 φ z :=
    ((smooth (h _ hz)).of_le (by simp)).comp _ (hc _ hz)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn φ S from fun _ hz => (hd _ hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ φ)
    (show ContinuousOn (fderiv ℝ φ) S from fun _ hz =>
      ((hd _ hz).continuousAt_fderiv (by simp)).continuousWithinAt)
  obtain ⟨c,hc',hh⟩ := compact_lower hs
    (show ContinuousOn A S from fun _ hz => (hc _ hz).continuousAt.continuousWithinAt) h
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    eventually_ge_atTop (B*L),eventually_ge_atTop (1/c)] with M hm h₁ h₂ h₃ Z a b hz hz'
  have hφ t (ht : t ∈ Icc a b) :
      HasDerivAt (metric (A ∘ Z)) (fderiv ℝ φ (Z t) (deriv Z t)) t :=
    ((hd _ (hz ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ (hz' _ ht).1.hasDerivAt
  refine ⟨hm,fun _ ht => h _ (hz ht),fun _ ht => (hφ _ ht).differentiableAt,
    fun _ ht => (hC _ (hz ht)).trans h₁,?_,?_⟩
  · intro t ht
    rw [(hφ t ht).deriv]
    exact ((fderiv ℝ φ (Z t)).le_opNorm _).trans
      ((mul_le_mul (hB _ (hz ht)) (hz' _ ht).2 (norm_nonneg _)
      ((norm_nonneg _).trans (hB _ (hz ht)))).trans h₂)
  intro t ht y
  apply le_trans _ (mul_le_mul_of_nonneg_right h₃ (nonnegative (h _ (hz ht)) y))
  rw [one_div,le_inv_mul_iff₀ hc']
  exact hh _ (hz ht) _
end Lyapunov
end ReturnLaws
