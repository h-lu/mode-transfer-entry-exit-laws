module

public import Statement
public import Proofs.SectionMap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Affine restrictions and fixed labels of the section -/

set_option synthInstance.maxHeartbeats 180000
namespace SectionJet
open Metric
variable {ι κ E F G L : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {K : Set ι} {S : ι → Set E} {f : ι → E → F} {g : ι → E → G}
  {k : ℕ}

variable {J : Set κ} {T : κ → Set L} {σ : κ → ι} {a : κ → L → E} {A : L →L[ℝ] E}

theorem Has.pull (h : Has K S f k) (hf : Smooth K S f)
    (hu : ∀ i ∈ J, UniqueDiffOn ℝ (T i)) (hi : MapsTo σ J K) (ha : Smooth J T a)
    (hA : ∀ i ∈ J, ∀ x ∈ T i, HasFDerivAt (a i) A x)
    (hs : ∀ i ∈ J, MapsTo (a i) (T i) (S (σ i))) :
    Has J T (fun i x => f (σ i) (a i x)) k := by
  have comp {u : ι → E → F} (h : Smooth K S u) :
      Smooth J T (fun i x => u (σ i) (a i x)) :=
    fun _ h₁ _ h₂ => (h _ (hi h₁) _ (hs _ h₁ h₂)).comp _ (ha _ h₁ _ h₂)
  have hb : Bound J T (fun i x => f (σ i) (a i x)) := by
    obtain ⟨C,hC,hh⟩ := h.val
    exact ⟨C,hC,fun _ h₁ _ h₂ => hh _ (hi h₁) _ (hs _ h₁ h₂)⟩
  induction k generalizing f with
  | zero => exact hb
  | succ k ih =>
    refine ⟨hb,fun v => ?_⟩
    have hp := hf.part (A v)
    refine (ih (h.2 (A v)) hp ?_).congr (comp hp) ((comp hf).part v) hu ?_
    · obtain ⟨C,hC,hh⟩ := (Has.val (h.2 (A v)))
      exact ⟨C,hC,fun _ h₁ _ h₂ => hh _ (hi h₁) _ (hs _ h₁ h₂)⟩
    intro i h₁ x h₂
    exact DFunLike.congr_fun ((((hf _ (hi h₁) _ (hs _ h₁ h₂)).differentiableAt
      (by simp)).hasFDerivAt.comp x (hA _ h₁ _ h₂)).fderiv).symm v

theorem All.pull (h : All K S f) (hu : ∀ i ∈ J, UniqueDiffOn ℝ (T i))
    (hi : MapsTo σ J K) (ha : Smooth J T a)
    (hA : ∀ i ∈ J, ∀ x ∈ T i, HasFDerivAt (a i) A x)
    (hs : ∀ i ∈ J, MapsTo (a i) (T i) (S (σ i))) :
    All J T (fun i x => f (σ i) (a i x)) :=
  ⟨hu,fun _ h₁ _ h₂ => (h.smooth _ (hi h₁) _ (hs _ h₁ h₂)).comp _ (ha _ h₁ _ h₂),
    fun k => (h.jet k).pull h.smooth hu hi ha hA hs⟩

theorem Has.fixed {c : ι → F} (hc : Bound K S (fun i _ => c i)) (k : ℕ) :
    Has K S (fun i _ => c i) k := by
  induction k generalizing c with
  | zero => exact hc
  | succ k ih =>
    refine ⟨hc,fun v => ?_⟩
    rw [show part v (fun (i : ι) (_ : E) => c i) = fun _ _ => 0 by funext i x; simp [part]]
    exact ih (c := fun _ => 0) ⟨1,one_pos,fun _ _ _ _ => by simp⟩

theorem All.fixed {c : ι → F} (hu : ∀ i ∈ K, UniqueDiffOn ℝ (S i))
    (hc : Bound K S (fun i _ => c i)) : All K S (fun i _ => c i) :=
  ⟨hu,fun _ _ _ _ => contDiffAt_const,Has.fixed hc⟩

theorem All.affine {A : E →L[ℝ] F} (hu : ∀ i ∈ K, UniqueDiffOn ℝ (S i))
    (hf : Smooth K S f) (hb : Bound K S f)
    (hA : ∀ i ∈ K, ∀ x ∈ S i, HasFDerivAt (f i) A x) : All K S f := by
  refine ⟨hu,hf,?_⟩
  rintro (_|k)
  · exact hb
  refine ⟨hb,fun v => ?_⟩
  have hc : All K S (fun _ _ => A v) :=
    fixed hu ⟨‖A v‖+1,by positivity,fun _ _ _ _ => le_add_of_nonneg_right zero_le_one⟩
  exact (hc.congr (hf.part v) hu (fun i hi x hx =>
    DFunLike.congr_fun (hA _ hi _ hx).fderiv.symm v)).jet k

end SectionJet
end ReturnLaws
