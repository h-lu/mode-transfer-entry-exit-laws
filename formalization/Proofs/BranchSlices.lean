module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A first-moment identity from the two sections of a subgraph -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def strip (F : ℝ → ℝ) (t y : ℝ) := if t*y < F t then t else 0

variable {F Ht : ℝ → ℝ}

theorem slice_y (ht : 0 < t) :
    strip F t = (Iio (F t/t)).indicator (fun _ => t) := by
  ext y
  simp [strip,indicator,lt_div_iff₀ ht,mul_comm t]

theorem slice_y_integral (ht : 0 < t) (hf : 0 < F t) :
    (∫ y in Ioi (0:ℝ), strip F t y) = F t := by
  rw [slice_y ht,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,
    Real.volume_real_Ioo,sub_zero,max_eq_left (div_pos hf ht).le,smul_eq_mul,
    div_mul_cancel₀ _ ht.ne']

theorem strip_integrable (hc : Continuous F) (hf : ∀ t > 0, 0 < F t)
    (hi : IntegrableOn F (Ioi 0)) :
    Integrable (Function.uncurry (strip F))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (Function.uncurry (strip F)) := by
    unfold Function.uncurry strip
    exact measurable_fst.ite (measurableSet_lt (measurable_fst.mul measurable_snd)
      (hc.measurable.comp measurable_fst)) measurable_const
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨?_,hi.congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change IntegrableOn (strip F t) (Ioi 0)
    rw [slice_y ht,integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,Iio_inter_Ioi]
    exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change F t = ∫ y in Ioi (0:ℝ), ‖strip F t y‖
    have he (y : ℝ) : ‖strip F t y‖ = strip F t y := by
      rw [Real.norm_eq_abs,abs_of_nonneg]
      unfold strip
      split
      · exact (show 0 < t from ht).le
      · exact le_rfl
    simp only [he,slice_y_integral ht (hf t ht)]

theorem slice_t_integral (hh : 0 < Ht y) (he : ∀ t > 0, t*y < F t ↔ t < Ht y) :
    (∫ t in Ioi (0:ℝ), strip F t y) = (1/2:ℝ)*(Ht y)^2 := by
  have ha : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      strip F t y = (Iio (Ht y)).indicator (fun t => t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [strip,he t ht,indicator]
  rw [integral_congr_ae ha,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hh.le,integral_id]
  ring

theorem layers (hc : Continuous F) (hf : ∀ t > 0, 0 < F t) (hi : IntegrableOn F (Ioi 0))
    (hh : ∀ y > 0, 0 < Ht y) (he : ∀ y > 0, ∀ t > 0, t*y < F t ↔ t < Ht y) :
    IntegrableOn (fun y => (Ht y)^2) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), F t) = (1/2:ℝ)*(∫ y in Ioi (0:ℝ), (Ht y)^2) := by
  have hm := strip_integrable hc hf hi
  have ht : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      (∫ t in Ioi (0:ℝ), strip F t y) = (1/2:ℝ)*(Ht y)^2 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy => slice_t_integral (hh y hy) (he y hy)
  refine ⟨(hm.integral_prod_right.const_mul (2:ℝ)).congr ?_,?_⟩
  · filter_upwards [ht] with y h
    change 2*(∫ t in Ioi (0:ℝ), strip F t y) = (Ht y)^2
    rw [h]; ring
  have hm' := integral_integral_swap (f := strip F) hm
  rw [integral_congr_ae ht,integral_const_mul] at hm'
  exact (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t h =>
    (slice_y_integral h (hf t h)).symm)).trans hm'

end Branch
end ReturnLaws
