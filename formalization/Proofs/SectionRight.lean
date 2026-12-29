module

public import Statement
public import Proofs.SectionLine
public import Proofs.UniformTaylor
public import Proofs.AdjointSeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform right Taylor bounds from individual smooth germs and a common positive interval -/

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

variable {I : Set ℝ} {f₀ f₁ g₁ : ℝ → F} {s : ℝ} {j : ℕ}

theorem deriv_continuous (h : ContDiffAt ℝ ∞ g₁ 0) (j : ℕ) :
    ContinuousAt (iteratedDeriv j g₁) 0 := by
  suffices ContDiffAt ℝ ∞ (iteratedDeriv j g₁) 0 from this.continuousAt
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih => rw [iteratedDeriv_succ]; exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem closed_bound {C : ℝ} (hs : 0 < s) (h : ContDiffAt ℝ ∞ g₁ 0)
    (hb : ∀ e ∈ Ioo 0 s, ‖iteratedDeriv j g₁ e‖ ≤ C) :
    ‖iteratedDeriv j g₁ 0‖ ≤ C :=
  le_of_tendsto ((deriv_continuous h j).norm.tendsto.mono_left nhdsWithin_le_nhds)
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs)).mono hb)

/-- Negative parameters are used only to choose a smooth germ.
All quantitative estimates are taken from the positive half-line. -/
theorem patch (hs : 0 < s) (hg : ContDiffAt ℝ ∞ g₁ 0)
    (ha : g₁ =ᶠ[𝓝[≥] 0] f₀) (he : EqOn f₁ f₀ (Ioo 0 s))
    (hd : ∀ e ∈ Ioo 0 s, ContDiffAt ℝ ∞ f₁ e) :
    ∃ y : ℝ → F, EqOn y f₀ (Ico 0 s) ∧ y =ᶠ[𝓝[≥] 0] f₀ ∧
      (∀ t ∈ Ico 0 s, ContDiffAt ℝ ∞ y t) ∧
      ∀ t ∈ Ioo 0 s, y =ᶠ[𝓝 t] f₁ := by
  let y := fun t => if 0 < t then f₁ t else g₁ t
  have hp (t) (ht : t ∈ Ioo 0 s) : y =ᶠ[𝓝 t] f₁ :=
    (isOpen_Ioi.eventually_mem ht.1).mono fun _ h => ite_eq_left h
  have hz : y =ᶠ[𝓝 0] g₁ := by
    have hw := eventually_nhdsWithin_iff.mp ha
    filter_upwards [hw,Iio_mem_nhds hs] with t ht hu
    by_cases ht' : 0 < t
    · exact (ite_eq_left ht').trans ((he ⟨ht',hu⟩).trans (ht ht'.le).symm)
    exact ite_eq_right ht'
  refine ⟨y,?_,(hz.filter_mono nhdsWithin_le_nhds).trans ha,?_,hp⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact hz.eq_of_nhds.trans (ha.eq_of_nhdsWithin self_mem_Ici)
    exact (hp t ⟨h,ht.2⟩).eq_of_nhds.trans (he ⟨h,ht.2⟩)
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t; exact hg.congr_of_eventuallyEq hz
  exact (hd t ⟨h,ht.2⟩).congr_of_eventuallyEq (hp t ⟨h,ht.2⟩)


theorem estimates {C B : ℝ} (hs : 0 < s) (hc : 0 < C)
    (hg : ContDiffAt ℝ ∞ g₁ 0) (ha : g₁ =ᶠ[𝓝[≥] 0] f₀) (he : EqOn f₁ f₀ (Ioo 0 s))
    (hd : ∀ e ∈ Ioo 0 s, ContDiffAt ℝ ∞ f₁ e)
    (hb : ∀ e ∈ Ioo 0 s, ‖iteratedDeriv j f₁ e‖ ≤ B)
    (hr : ∀ e ∈ Ioo 0 s, ‖iteratedDeriv (j+1) f₁ e‖ ≤ C) :
    ‖coeff j f₀‖ ≤ ‖(j.factorial:ℝ)⁻¹‖ * B ∧ ∀ e ∈ Ioo 0 s,
      ‖f₀ e - trunc j (fun k => coeff k f₀) e‖ ≤ C*e^(j+1) := by
  obtain ⟨y,hy,h₀,hc',hp⟩ := patch hs hg ha he hd
  have hy₀ := hc' 0 ⟨le_rfl,hs⟩
  have hj := Adjoint.right_coeff h₀
  have hyb (k : ℕ) (M : ℝ) (h : ∀ e ∈ Ioo 0 s, ‖iteratedDeriv k f₁ e‖ ≤ M) :
      ∀ e ∈ Ico 0 s, ‖iteratedDeriv k y e‖ ≤ M := by
    have hh (e) (he : e ∈ Ioo 0 s) : ‖iteratedDeriv k y e‖ ≤ M := by
      rw [(hp e he).iteratedDeriv_eq]
      exact h e he
    intro e he
    rcases he.1.eq_or_lt with h|h
    · subst e; exact closed_bound hs hy₀ hh
    exact hh e ⟨h,he.2⟩
  constructor
  · rw [← hj,coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
      (hy₀.of_le (by simp)) self_mem_Ici,norm_smul]
    exact mul_le_mul_of_nonneg_left (hyb _ _ hb _ ⟨le_rfl,hs⟩) (norm_nonneg _)
  intro e he'
  have ht : Icc 0 e ⊆ Ico 0 s := fun _ hh => ⟨hh.1,hh.2.trans_lt he'.2⟩
  have hp' := trunc_remainder (J := j) he'.1 hc.le
    (fun t hm => hc' t (ht hm)) (fun t hm => hyb _ _ hr t (ht hm))
  simpa only [hy (ht (right_mem_Icc.mpr he'.1.le)),hj] using hp'

end SectionJet
end ReturnLaws
