module

public import Statement
public import Proofs.LateUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform control of the moving tangent up to the axis -/

namespace Surface
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Surface E}
    {x m a b r ρ C e : ℝ}

theorem vertical_deriv (hd : DifferentiableAt ℝ (slice V e) (x,m)) :
    HasDerivAt (V e x) (fderiv ℝ (slice V e) (x,m) (0,1)) m := by
  exact hd.hasFDerivAt.comp_hasDerivAt m
    ((hasDerivAt_const m x).prodMk (hasDerivAt_id' m))

namespace Expansion
variable (h : Expansion V 2 a b r ρ C)
include h

theorem tangent_close (hc : 0 < C) :
    ∃ K > 0, ∀ e ∈ Icc 0 ρ, e ≤ 1 → ∀ x ∈ Icc a b, ∀ m ∈ Icc (-r) r,
      ‖deriv (V e x) m - deriv (V 0 x) m‖ ≤ K*e := by
  have hh : ContinuousOn (fderiv ℝ (lead V)) (Icc a b ×ˢ Icc (-r) r) :=
    fun z hz => ((h z hz).2.1.continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  refine ⟨C+max K 0,by positivity,?_⟩
  intro e he he' x hx m hm
  have he₀ : (0:ℝ) ∈ Icc 0 ρ := ⟨le_rfl,he.1.trans he.2⟩
  have ha := (h.slice_at he hx hm).differentiableAt (by simp)
  have hb := (h.slice_at he₀ hx hm).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (lead V) (x,m) :=
    (h (x,m) ⟨hx,hm⟩).2.1.differentiableAt (by simp)
  have hr := ((h (x,m) ⟨hx,hm⟩).2.2 _ he).2 1 (by decide)
  rw [norm_iteratedFDeriv_one] at hr
  change ‖fderiv ℝ (slice V e - slice V 0 - e • lead V) (x,m)‖ ≤ _ at hr
  rw [fderiv_sub (ha.sub hb) (hl.const_smul e),fderiv_sub ha hb,fderiv_const_smul hl] at hr
  have hi := norm_le_norm_sub_add (fderiv ℝ (slice V e) (x,m) - fderiv ℝ (slice V 0) (x,m))
    (e • fderiv ℝ (lead V) (x,m))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he.1] at hi
  rw [(vertical_deriv ha).deriv,(vertical_deriv hb).deriv,← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [show ‖((0,1):ℝ × ℝ)‖ = 1 by simp [Prod.norm_def],mul_one]
  have hv := mul_le_mul_of_nonneg_left ((hK (x,m) ⟨hx,hm⟩).trans (le_max_left K 0)) he.1
  have hs := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he.1 he') hc.le
  linarith


theorem relative (hc : 0 < C) (hz : ∀ e ∈ Icc 0 ρ, ∀ x ∈ Icc a b, V e x 0 = 0) :
    ∃ K > 0, ∀ e ∈ Icc 0 ρ, e ≤ 1 → ∀ x ∈ Icc a b, ∀ m ∈ Icc 0 r,
      ‖V e x m - V 0 x m‖ ≤ K*e*m := by
  obtain ⟨K,hK,hk⟩ := h.tangent_close hc
  refine ⟨K,hK,?_⟩
  intro e he he' x hx m hm
  have he₀ : (0:ℝ) ∈ Icc 0 ρ := ⟨le_rfl,he.1.trans he.2⟩
  have hi : Icc 0 m ⊆ Icc (-r) r := Icc_subset_Icc (neg_nonpos.mpr (hm.1.trans hm.2)) hm.2
  have hd (u : ℝ) (hu : u ∈ Icc 0 m) (t : ℝ) (ht : t ∈ Icc 0 ρ) :=
    (vertical_deriv ((h.slice_at ht hx (hi hu)).differentiableAt (by simp))).differentiableAt
  have hv : ∀ u ∈ Icc 0 m, ‖deriv (V e x - V 0 x) u‖ ≤ K*e := by
    intro u hu
    rw [deriv_sub (hd _ hu e he) (hd _ hu 0 he₀)]
    exact hk _ he he' _ hx _ (hi hu)
  have hl := (convex_Icc 0 m).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd _ hu e he).sub (hd _ hu 0 he₀)) hv
    (left_mem_Icc.mpr hm.1) (right_mem_Icc.mpr hm.1)
  simpa only [Pi.sub_apply,hz _ he _ hx,hz _ he₀ _ hx,sub_self,sub_zero,
    Real.norm_eq_abs,abs_of_nonneg hm.1] using hl

end Expansion
end Surface
end ReturnLaws
