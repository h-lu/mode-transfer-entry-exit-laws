module

public import Statement
public import Proofs.BoundedLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Finite-order estimates for parameter integrals on arbitrary measure spaces -/

namespace SmoothLimit
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k j n : ℕ} {C D ε r : ℝ} {f g : E → F} {u : ℕ → E → F}
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [FiniteDimensional ℝ E]
  {p : α → E → F} {B : ℕ → α → ℝ}

theorem measurable_tangent (hm : ∀ x, AEStronglyMeasurable (fun t => p t x) μ)
    (hd : ∀ᵐ t ∂μ, Differentiable ℝ (p t)) (x : E) :
    AEStronglyMeasurable (fun t => fderiv ℝ (p t) x) μ := by
  have hv (v : E) : AEStronglyMeasurable (fun t => fderiv ℝ (p t) x v) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f := fun h t => h⁻¹ • (p t (x+h • v) - p t x))
      (fun h => ((hm _).sub (hm _)).const_smul _) ?_
    exact hd.mono fun _ ht => ((ht x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  let b := Module.finBasis ℝ E
  let L := fun i => ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have he : (fun t => fderiv ℝ (p t) x) = fun t => ∑ i, L i (fderiv ℝ (p t) x (b i)) := by
    ext t v
    rw [sum_apply]
    change _ = ∑ i, b.repr v i • fderiv ℝ (p t) x (b i)
    exact (congrArg (fderiv ℝ (p t) x) (b.sum_repr v)).symm.trans (by rw [map_sum]; simp only [map_smul])
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (L i).continuous.comp_aestronglyMeasurable (hv _)

theorem smooth_integral (hm : ∀ x, AEStronglyMeasurable (fun t => p t x) μ)
    (hd : ∀ᵐ t ∂μ, ContDiff ℝ k (p t))
    (hb : ∀ i ≤ k, ∀ᵐ t ∂μ, ∀ x, ‖iteratedFDeriv ℝ i (p t) x‖ ≤ B i t)
    (hi : ∀ i ≤ k, Integrable (B i) μ) :
    ContDiff ℝ k (fun x => ∫ t, p t x ∂μ) ∧
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun x => ∫ t, p t x ∂μ) x‖ ≤ ∫ t, B i t ∂μ := by
  have h₀ (x) : ∀ᵐ t ∂μ, ‖p t x‖ ≤ B 0 t :=
    (hb 0 (Nat.zero_le k)).mono fun t ht => by simpa only [norm_iteratedFDeriv_zero] using ht x
  have he (x) : ‖∫ t, p t x ∂μ‖ ≤ ∫ t, B 0 t ∂μ :=
    norm_integral_le_of_norm_le (hi 0 (Nat.zero_le _)) (h₀ _)
  induction k generalizing F B with
  | zero =>
    refine ⟨?_,fun i hi x => ?_⟩
    · rw [Nat.cast_zero,contDiff_zero]
      exact continuous_of_dominated hm h₀ (hi _ le_rfl) (hd.mono fun _ ht => ht.continuous)
    · rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
      exact he x
  | succ k ih =>
    have hh := hd.mono fun _ ht => ht.differentiable (by simp)
    have h₁ : ∀ᵐ t ∂μ, ∀ x, ‖fderiv ℝ (p t) x‖ ≤ B 1 t :=
      (hb 1 (by omega)).mono fun t ht x => by simpa only [norm_iteratedFDeriv_one] using ht x
    have h₂ (x) : HasFDerivAt (fun x => ∫ t, p t x ∂μ) (∫ t, fderiv ℝ (p t) x ∂μ) x :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x t => p t x)
        (F' := fun x t => fderiv ℝ (p t) x) univ_mem (Eventually.of_forall hm)
        ((hi 0 (Nat.zero_le _)).mono' (hm _) (h₀ _)) (measurable_tangent hm hh x)
        (h₁.mono fun _ ht x _ => ht x) (hi 1 (by omega))
        (hh.mono fun _ ht x _ => (ht x).hasFDerivAt)
    have hg : fderiv ℝ (fun x => ∫ t, p t x ∂μ) =
        fun x => ∫ t, fderiv ℝ (p t) x ∂μ := funext fun _ => (h₂ _).fderiv
    obtain ⟨hs,hn⟩ := ih (p := fun t => fderiv ℝ (p t)) (B := fun i => B (i+1))
      (measurable_tangent hm hh) (hd.mono fun _ ht => ht.fderiv_right (by simp))
      (fun i hi => by simpa only [norm_iteratedFDeriv_fderiv] using hb (i+1) (by omega))
      (fun i hi' => hi _ (by omega)) (fun x => h₁.mono fun _ ht => ht x) (fun x =>
        norm_integral_le_of_norm_le (hi 1 (by omega)) (h₁.mono fun _ ht => ht x))
    · refine ⟨?_,?_⟩
      · rw [Nat.cast_succ,contDiff_succ_iff_fderiv,hg]
        exact ⟨fun _ => (h₂ _).differentiableAt,by simp,hs⟩
      intro i hi' x
      cases i with
      | zero => rw [norm_iteratedFDeriv_zero]; exact he _
      | succ i =>
        rw [← norm_iteratedFDeriv_fderiv,hg]
        exact hn i (by omega) x

end SmoothLimit
end ReturnLaws
