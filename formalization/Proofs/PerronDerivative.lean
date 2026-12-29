module

public import Statement
public import Proofs.PerronPast

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Derivative of the response at the observation time -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}
variable {H : Split n} {f g : ℝ → Vec n}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem ic_primitive {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : ℝ → Y} (hc : ContinuousOn p (Ici 0)) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x => ∫ s in (0:ℝ)..x, p s) (p t) (Ici 0) t := by
  have hi : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  apply (Volterra.primitive (hc.mono Icc_subset_Ici_self)
    (left_mem_Icc.mpr (ht.trans hi.2)) hi).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (by linarith : t < t+1))] with x hx hy
  exact ⟨hx,le_of_lt hy⟩

theorem ic_tail {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : ℝ → Y} (hc : ContinuousOn p (Ici 0)) (hi : IntegrableOn p (Ioi 0)) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x => ∫ s in Ioi x, p s) (-p t) (Ici 0) t := by
  have he (u : ℝ) (hu : u ∈ Ici 0) : (∫ s in Ioi u, p s) =
      (∫ s in Ioi 0, p s) - (∫ s in (0:ℝ)..u, p s) := by
    rw [eq_sub_iff_add_eq',intervalIntegral.integral_of_le hu,
      ← setIntegral_union (show Disjoint (Ioc (0:ℝ) u) (Ioi u) from disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_gt h₂) measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hu)),
      Ioc_union_Ioi_eq_Ioi hu]
  exact ((ic_primitive hc ht).const_sub _).congr he (he t ht)

namespace Split.Margin
variable (h : H.Margin k ν C)
include h

theorem continuous (hf : Load f ν D) : ContinuousOn (H.past f) (Ici 0) := by
  have hc : ContinuousOn (fun s => H.kernel s (f s)) (Ici 0) :=
    H.kernel_cont.continuousOn.clm_apply hf.cont
  refine ContinuousOn.congr (f := fun t => -H.P (∫ s in (0:ℝ)..t, f s) +
    semi H.block (-t) (∫ s in Ioi t, H.kernel s (f s))) ?_ (fun t ht => h.past_kernel hf ht)
  intro t ht
  exact ((H.P.continuous.continuousAt.comp_continuousWithinAt
    (ic_primitive hf.cont ht).continuousWithinAt).neg).add
    (((semi_cont H.block).comp continuous_neg).continuousWithinAt.clm_apply
      (ic_tail hc (h.stable_integrable hf) ht).continuousWithinAt)

theorem zero_test (hf : Load f ν D) : H.w (H.past f 0) = 0 := by
  simp [h.center hf le_rfl]

theorem derivative (hf : Load f ν D) :
    HasDerivWithinAt (H.past f) (-(H.A (H.past f 0) + f 0)) (Ici 0) 0 := by
  have hc : ContinuousOn (fun s => H.kernel s (f s)) (Ici 0) :=
    H.kernel_cont.continuousOn.clm_apply hf.cont
  have hp := ((H.P.hasFDerivAt.comp_hasDerivWithinAt _ (ic_primitive hf.cont le_rfl)).neg)
  have hs := ((semi_deriv H.block (-(0:ℝ))).scomp _ (hasDerivAt_id' (0:ℝ)).neg)
  have hq := hs.hasDerivWithinAt.clm_apply (ic_tail hc (h.stable_integrable hf) le_rfl)
  have hd := (hp.add hq).congr (f₁ := H.past f) (fun _ ht => h.past_kernel hf ht)
    (h.past_kernel hf le_rfl)
  apply hd.congr_deriv
  have he := h.past_kernel hf (le_refl 0)
  simp only [intervalIntegral.integral_same,map_zero,neg_zero,zero_add,semi_zero,
    one_apply_eq_self] at he
  simp only [Function.comp_def,kernel_zero,neg_zero,semi_zero,mul_one,neg_one_smul,
    neg_apply,one_apply_eq_self,← he]
  rw [block,sub_apply,H.project (H.past f 0),h.zero_test hf,zero_smul,sub_zero,
    remove,project]
  abel

end Split.Margin
end Perron
end ReturnLaws
