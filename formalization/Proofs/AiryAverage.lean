module

public import Statement
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiating a parameter integral on a closed interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

theorem interval_delta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in x..y, g t) = f y - f x := by
  have hs := uIcc_subset_Icc hx hy
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht => (hf t (hs ht)).continuousWithinAt.mono hs) _
    (hg.mono hs).intervalIntegrable
  intro t ht
  have hu : Icc a b ∈ 𝓝 t :=
    mem_of_superset (Icc_mem_nhds ht.1 ht.2) hs
  exact ((hf _ (mem_of_mem_nhds hu)).hasDerivAt hu).hasDerivWithinAt

theorem mean_cont {T : Type} [TopologicalSpace T] {J : Set T} {f : T → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (J ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun p => ∫ t in (0:ℝ)..1, f p t) J := by
  let g := fun p : J => fun t => f p (projIcc (0:ℝ) 1 zero_le_one t).val
  have hp : Continuous g.uncurry := by
    have hh : Continuous (fun p : J × ℝ =>
        (p.1.val,(projIcc 0 1 zero_le_one p.2).val)) := by fun_prop
    exact hf.comp_continuous hh fun p => ⟨p.1.property,(projIcc 0 1 zero_le_one p.2).property⟩
  have hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hp 0 1
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hh.congr
  intro p
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [g,projIcc_of_mem zero_le_one (show t ∈ Icc (0:ℝ) 1 by
    simpa only [uIcc_of_le zero_le_one] using ht)]

theorem mean_deriv {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Icc a b ×ˢ Icc (0:ℝ) 1))
    (hg : ContinuousOn g.uncurry (Icc a b ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ y ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x => f x t) (g y t) (Icc a b) y)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ t in (0:ℝ)..1, f u t)
      (∫ t in (0:ℝ)..1, g x t) (Icc a b) x := by
  have hi := (Volterra.primitive (mean_cont hg) hx hx).add_const (∫ t in (0:ℝ)..1, f x t)
  apply hi.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hs := uIcc_subset_Icc hx hy
    have ht : IntegrableOn g.uncurry (uIoc x y ×ˢ uIoc 0 1) := by
      apply (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      rintro ⟨r,t⟩ ⟨hr,ht⟩
      exact ⟨hs (uIoc_subset_uIcc hr),by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht⟩
    have hv {z : ℝ} (hz : z ∈ Icc a b) : IntervalIntegrable (f z) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact hf.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hz,ht⟩
    rw [intervalIntegral_intervalIntegral_swap ht,← sub_eq_iff_eq_add,
      ← intervalIntegral.integral_sub (hv hy) (hv hx)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (interval_delta (g := fun u => g u t)
      (hg.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu,ht⟩)
      (fun u hu => hd u hu t ht) hx hy).symm
  simp

end Airy
end ReturnLaws
