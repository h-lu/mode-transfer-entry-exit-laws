module

public import Statement
public import Proofs.DuoCuts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Sign reversal at simple endpoints of a negative interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

variable {Q : ℝ → ℝ}

theorem left_sign (hlr : l < r) (hz : Q l = 0) (hd : deriv Q l ≠ 0)
    (hn : ∀ t ∈ Ioo l r, Q t < 0) :
    deriv Q l < 0 ∧ ∀ᶠ t in 𝓝 l, t < l → 0 < Q t := by
  have hf : DifferentiableAt ℝ Q l := differentiableAt_of_deriv_ne_zero hd
  have h : deriv Q l < 0 := by
    refine lt_of_le_of_ne ?_ hd
    apply le_of_tendsto (hf.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE l))
    filter_upwards [Ioo_mem_nhdsGT hlr] with t ht
    rw [slope_def_field,hz,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hn t ht).le (sub_nonneg.mpr ht.1.le)
  have hu : dslope Q l l < 0 := by rwa [dslope_same]
  refine ⟨h,?_⟩
  filter_upwards [(continuousAt_dslope_same.mpr hf).eventually (gt_mem_nhds hu)] with t ht htl
  change dslope Q l t < 0 at ht
  rw [dslope_of_ne _ htl.ne,slope_def_field,hz,sub_zero] at ht
  exact lt_of_not_ge fun hh => ht.not_ge (div_nonneg_of_nonpos hh (sub_nonpos.mpr htl.le))

theorem right_sign (hlr : l < r) (hz : Q r = 0) (hd : deriv Q r ≠ 0)
    (hn : ∀ t ∈ Ioo l r, Q t < 0) :
    0 < deriv Q r ∧ ∀ᶠ t in 𝓝 r, r < t → 0 < Q t := by
  have hf : DifferentiableAt ℝ Q r := differentiableAt_of_deriv_ne_zero hd
  have h : 0 < deriv Q r := by
    refine lt_of_le_of_ne ?_ hd.symm
    apply ge_of_tendsto (hf.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE r))
    filter_upwards [Ioo_mem_nhdsLT hlr] with t ht
    rw [slope_def_field,hz,sub_zero]
    exact div_nonneg_of_nonpos (hn t ht).le (sub_nonpos.mpr ht.2.le)
  have hu : 0 < dslope Q r r := by rwa [dslope_same]
  refine ⟨h,?_⟩
  filter_upwards [(continuousAt_dslope_same.mpr hf).eventually (lt_mem_nhds hu)] with t ht hrt
  change 0 < dslope Q r t at ht
  rw [dslope_of_ne _ hrt.ne',slope_def_field,hz,sub_zero] at ht
  exact lt_of_not_ge fun hh => ht.not_ge (div_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hrt.le))

theorem turns {F : ℝ → Op n} (hf : ContDiff ℝ ∞ F) (hlr : l < r)
    (hl : Q l = 0) (hr : Q r = 0) (hL : deriv Q l ≠ 0) (hR : deriv Q r ≠ 0)
    (hn : ∀ t ∈ Ioo l r, Q t < 0) (hp : ∀ t ∈ Icc l r, Tested (F t) p) :
    ∃ a b, Turns Q a l r b ∧ ∀ t ∈ Icc a b, Tested (F t) p := by
  have he (t) (ht : t ∈ Icc l r) : ∀ᶠ u in 𝓝 t, Tested (F u) p :=
    Tested.eventually (L := fun _ => p) (hp t ht) hf.contDiffAt contDiffAt_const
  obtain ⟨a,ha,h₁⟩ := extend_left (((left_sign hlr hl hL hn).2).and
    (he l (left_mem_Icc.mpr hlr.le)))
  obtain ⟨b,hb,h₂⟩ := extend_right (((right_sign hlr hr hR hn).2).and
    (he r (right_mem_Icc.mpr hlr.le)))
  refine ⟨a,b,⟨ha,hlr,hb,hl,hr,hL,hR,hn,?_⟩,?_⟩
  · rintro t (h|h)
    · exact (h₁ t ⟨h.1,h.2.le⟩).1 h.2
    exact (h₂ t ⟨h.1.le,h.2⟩).1 h.1
  intro t ht
  rcases le_total t l with h|h
  · exact (h₁ _ ⟨ht.1,h⟩).2
  rcases le_total t r with ht'|ht'
  · exact hp _ ⟨h,ht'⟩
  exact (h₂ _ ⟨ht',ht.2⟩).2

end Duo
end ReturnLaws
