module

public import Statement
public import Proofs.SecondaryShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform normalized evolution for a compact family of bounded-speed matrix paths -/

open Metric
namespace Lyapunov
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {A : E → Op n} {η L a b e : ℝ} {Z : ℝ → E} {g : ℝ → ℝ}

def Speed (Z : ℝ → E) (a b L : ℝ) :=
  ∀ x ∈ Icc a b, DifferentiableAt ℝ Z x ∧ ‖deriv Z x‖ ≤ L

theorem Speed.distance (h : Speed Z a b L) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    dist (Z t) (Z s) ≤ L*(t-s) := by
  have hb := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h _ hx).1.hasDerivAt.hasDerivWithinAt)
    (fun _ hx => (h _ hx).2) hs ⟨hs.1.trans ht.1,ht.2⟩
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1),← dist_eq_norm] at hb

def baseline (A : E → Op n) (Z : ℝ → E) (η x : ℝ) := absc (A (Z x)) + η

theorem speed_bound (hn : 0 < n) (hs : IsCompact S) (ha : ContinuousOn A S)
    (hη : 0 < η) (hL : 0 < L) :
    ∃ M > 0, Small fun e => ∀ a b, b-a ≤ L → ∀ Z : ℝ → E,
      MapsTo Z (Icc a b) S → Speed Z a b L →
      OnPairs a b (fun s t => ‖normEvol (A ∘ Z) (baseline A Z η) e t s‖ ≤ M) := by
  let H := buffered η ∘ A
  have hh := (buffered_cont hn η).comp_continuousOn ha
  obtain ⟨C,hC,r,hr,hd⟩ := local_frozen hs hh (fun _ _ => buffered_below hη _)
  have hc := one_pos.trans_le hC
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L/(r/L)) (by norm_num : (1:ℝ)<2)
  refine ⟨(2*C)^(2^j:ℕ),by positivity,?_⟩
  filter_upwards [hd] with e he a b hab Z hz hw
  let g := baseline A Z η
  have hf : ContinuousOn (A ∘ Z) (Icc a b) :=
    ha.comp (fun x hx => (hw x hx).1.continuousAt.continuousWithinAt) hz
  have hg : ContinuousOn g (Icc a b) :=
    ((absc_continuous hn).comp_continuousOn hf).add continuousOn_const
  have hv := evolves_of_continuous hf e
  have hb : OnPairs a b fun s t => t-s ≤ r/L → ‖normEvol (A ∘ Z) g e t s‖ ≤ 2*C := by
    intro s h₁ t h₂ hst
    apply (he.1 (Z s) (hz h₁) s t).bounded hv hg h₁ h₂
    intro x hx
    have ht := Icc_subset_Icc h₁.1 h₂.2 hx
    have ht' : dist (Z x) (Z s) ≤ r := by
      apply (hw.distance h₁ ⟨hx.1,ht.2⟩).trans
      rw [mul_comm,← le_div_iff₀ hL]
      exact (sub_le_sub_right hx.2 s).trans hst
    exact (he.2 _ (hz ht) _ (hz h₁) ht').trans (half_le_self (tolerance_pos hc).le)
  have chain : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ y ∈ Icc s t,
      normEvol (A ∘ Z) g e t y * normEvol (A ∘ Z) g e y s = normEvol (A ∘ Z) g e t s :=
    fun _ h₁ _ h₂ _ hy => normEvol_chain hv hg ⟨h₁.1.trans h₂.1,h₂.2⟩
      (Icc_subset_Icc h₁.1 h₂.2 hy) h₁
  intro s h₁ t h₂
  apply dyadic_map_bound (V := normEvol (A ∘ Z) g e) chain (by positivity : 0 ≤ 2*C)
    hb j s h₁ t h₂
  linarith only [h₁.1,h₂.2,hab,(div_lt_iff₀ (div_pos hr hL)).mp hj]

theorem fast_maps (hn : 0 < n) (hs : IsCompact S) (ha : ContinuousOn A S)
    (hη : 0 < η) (hL : 0 < L) :
    ∃ M > 0, Small fun e => ∀ a b, b-a ≤ L → ∀ Z : ℝ → E,
      MapsTo Z (Icc a b) S → Speed Z a b L → ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      (∀ x ∈ Icc a b, Below (A (Z x)) (g x - 2*η)) →
      OnPairs a b (fun s t => ‖normEvol (A ∘ Z) g e t s‖ ≤ M*Real.exp (-η*((t-s)/e))) := by
  obtain ⟨M,hM,hb⟩ := speed_bound hn hs ha hη hL
  refine ⟨M,hM,?_⟩
  filter_upwards [hb,ScaleLimit.pos] with e hm he a b hab Z hz hw g hg ht s h₁ t h₂
  have hsub := Icc_subset_Icc h₁.1 h₂.2
  have hf : ContinuousOn (A ∘ Z) (Icc a b) :=
    ha.comp (fun x hx => (hw x hx).1.continuousAt.continuousWithinAt) hz
  have hi : ContinuousOn (baseline A Z η) (Icc a b) :=
    ((absc_continuous hn).comp_continuousOn hf).add continuousOn_const
  have hj := intervalIntegral.integral_mono_on (μ := volume) h₂.1
    ((hi.mono hsub).intervalIntegrable_of_Icc h₂.1)
    (((hg.sub continuousOn_const).mono hsub).intervalIntegrable_of_Icc h₂.1)
    (g := fun x => g x - η) (fun x hx => by
      unfold baseline
      linarith only [(Below.iff_absc hn).mp (ht x (hsub hx))])
  rw [intervalIntegral.integral_sub ((hg.mono hsub).intervalIntegrable_of_Icc h₂.1)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hj
  rw [rate_change _ _ (baseline A Z η),norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm M]
  refine mul_le_mul ?_ (hm _ _ hab _ hz hw s h₁ t h₂) (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hj]) he.le

end Lyapunov
end ReturnLaws
