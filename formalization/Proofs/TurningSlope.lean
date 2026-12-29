module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiating an interval integral with a fixed null exceptional set -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

theorem integral_variation {f : ℝ → ℝ → ℂ} {D : ℝ → ℂ} {g : ℝ → ℝ} {A : ℝ → Prop}
    (hab : a ≤ b) (hc : ∀ᶠ e in 𝓝 0, ContinuousOn (f e) (Icc a b))
    (hg : IntervalIntegrable g volume a b) (ha : ∀ᵐ t, t ∈ Icc a b → A t)
    (hd : ∀ t ∈ Icc a b, A t → HasDerivAt (fun e => f e t) (D t) 0)
    (hb : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc a b, A t →
      ‖slope (fun p => f p t) 0 e‖ ≤ g t) :
    IntervalIntegrable D volume a b ∧
    HasDerivAt (fun e => ∫ t in a..b, f e t) (∫ t in a..b, D t) 0 := by
  let F := fun (e t : ℝ) => slope (fun p => f p t) 0 e
  have hs : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have h0 := hc.self_of_nhds
  have hm : ∀ᶠ e in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (F e) (volume.restrict (uIoc a b)) := by
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with e he
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    simp only [F,slope_def_module]
    exact continuousOn_const.smul ((he.sub h0).mono hs)
  have hl : ∀ᵐ t, t ∈ uIoc a b → Tendsto (fun e => F e t) (𝓝[≠] 0) (𝓝 (D t)) := by
    filter_upwards [ha] with t ht hu
    exact hasDerivAt_iff_tendsto_slope.mp (hd t (hs hu) (ht (hs hu)))
  constructor
  · apply hg.mono_fun'
    · obtain ⟨u,hu,hum⟩ := exists_seq_forall_of_frequently hm.frequently
      apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => F (u n)) hum
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hl] with t ht hu'
      exact (ht hu').comp hu
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
      filter_upwards [hl,ha] with t ht ha' hu
      exact le_of_tendsto (ht hu).norm (hb.mono fun e he => he t (hs hu) (ha' (hs hu)))
  · rw [hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ᵐ t, t ∈ uIoc a b → ‖F e t‖ ≤ g t := by
      filter_upwards [hb] with e he
      filter_upwards [ha] with t ht hu
      exact he t (hs hu) (ht (hs hu))
    apply (intervalIntegral.tendsto_integral_filter_of_dominated_convergence g hm hbound hg hl).congr'
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with e he
    simp only [F,slope_def_module,intervalIntegral.integral_smul,
      intervalIntegral.integral_sub (he.intervalIntegrable_of_Icc hab) (h0.intervalIntegrable_of_Icc hab)]

end Turning
end ReturnLaws
