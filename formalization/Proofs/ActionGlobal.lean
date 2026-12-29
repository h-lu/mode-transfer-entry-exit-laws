module

public import Statement
public import Proofs.ActionTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Whole-line integrability and a uniform comparison on expanding intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Action
variable {a b c d u v t x y R A B C L D K η α tol : ℝ} {f g : ℝ → ℝ}

theorem global_bound (hf : Continuous f) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (ht : ∀ t, R ≤ |t| → |f t| ≤ A/|t|^2) :
    Integrable f ∧
    (∫ t, |f t|) ≤ (∫ t in -R..R, |f t|) + 2*(A/R) ∧
    |(∫ t, f t) - (∫ t in -R..R, f t)| ≤ 2*(A/R) := by
  have h : ∀ᶠ r : ℝ in atTop,
      (∫ t in -r..r, |f t|) ≤ (∫ t in -R..R, |f t|) + 2*(A/R) ∧
      |(∫ t in -r..r, f t) - (∫ t in -R..R, f t)| ≤ 2*(A/R) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    simpa only [zero_mul,add_zero] using
      two_sides hR (neg_le_neg hr) hr hA le_rfl hf.continuousOn
        (fun t _ h' => by simpa using ht t h')
  have hi : Integrable f := by
    apply integrable_of_intervalIntegral_norm_bounded ((∫ t in -R..R, |f t|) + 2*(A/R))
      (fun r => hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id
    simpa only [Real.norm_eq_abs,id] using h.mono (fun _ hx => hx.1)
  have hu := intervalIntegral_tendsto_integral hi.abs tendsto_neg_atTop_atBot tendsto_id
  have hv := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  exact ⟨hi,le_of_tendsto hu (h.mono fun _ hx => hx.1),
    le_of_tendsto (hv.sub_const _).abs (h.mono fun _ hx => hx.2)⟩

theorem core_bound (hR : 0 ≤ R) (hc : ∀ t ∈ Icc (-R) R, |f t| ≤ C) :
    (∫ t in -R..R, |f t|) ≤ C * (2*R) := by
  have hh : ‖∫ t in -R..R, |f t|‖ ≤ C * |R-(-R)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      rw [Real.norm_eq_abs,abs_abs]
      rw [uIoc_of_le (neg_le_self hR)] at ht
      exact hc t (Ioc_subset_Icc_self ht))
  rw [sub_neg_eq_add,← two_mul,abs_of_nonneg (by positivity)] at hh
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh


theorem core_diff (hR : 0 ≤ R) (hf : ContinuousOn f (Icc (-R) R))
    (hg : ContinuousOn g (Icc (-R) R)) (hc : ∀ t ∈ Icc (-R) R, |f t - g t| ≤ C) :
    |(∫ t in -R..R, f t) - (∫ t in -R..R, g t)| ≤ C*(2*R) := by
  have hm := neg_le_self hR
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hm)
    (hg.intervalIntegrable_of_Icc hm)]
  exact (intervalIntegral.abs_integral_le_integral_abs hm).trans (core_bound hR hc)

theorem compare (hR : 1 ≤ R) (ha : a ≤ -R) (hb : R ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc a b)) (hg : Continuous g)
    (h₁ : ∀ t ∈ Icc a b, R ≤ |t| → |f t| ≤ A/|t|^2 + B/|t|)
    (h₂ : ∀ t, R ≤ |t| → |g t| ≤ A/|t|^2)
    (h₃ : ∀ t ∈ Icc (-R) R, |f t - g t| ≤ C)
    (h₄ : C*(2*R) + 4*(A/R) + B*(Real.log (-a) + Real.log b) ≤ tol) :
    (∫ t in a..b, |f t|) ≤ (∫ t, |g t|) + tol ∧
    |(∫ t in a..b, f t) - (∫ t, g t)| ≤ tol := by
  have hr := zero_le_one.trans hR
  have hl := hf.mono (Icc_subset_Icc ha hb)
  obtain ⟨hi,_,hgt⟩ := global_bound hg hR hA h₂
  obtain ⟨hf₁,hf₂⟩ := two_sides hR ha hb hA hB hf h₁
  constructor
  · have hfc := core_diff hr hl.abs hg.continuousOn.abs (fun t ht =>
      (abs_abs_sub_abs_le _ _).trans (h₃ t ht))
    have hgc : (∫ t in -R..R, |g t|) ≤ ∫ t, |g t| := by
      rw [intervalIntegral.integral_of_le (neg_le_self hr)]
      exact setIntegral_le_integral hi.abs (Eventually.of_forall fun t => abs_nonneg _)
    linarith only [hf₁,(abs_le.mp hfc).2,hgc,h₄,div_nonneg hA hr]
  have hfc := core_diff hr hl hg.continuousOn h₃
  rw [abs_le] at hf₂ hfc hgt ⊢
  constructor <;> linarith only [hf₂,hfc,hgt,h₄]

end Action
end ReturnLaws
