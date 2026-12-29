module

public import Statement
public import Proofs.AiryAsymptotics

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Global normalization by the Wronskian -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

theorem convergence {f : ℝ → ℝ} (hf : ∀ r > 0, |f r-x| ≤ C/r^6) :
    Tendsto f atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop (a := C) (tendsto_pow_atTop (by decide : 6 ≠ 0)))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [Real.dist_eq]
  exact hf r hr

theorem grow_limit (n : ℕ) : Tendsto (grow n) atTop (𝓝 1) :=
  convergence fun _ hr => grow_close n hr

theorem recess_limit (n : ℕ) : Tendsto (recess n) atTop (𝓝 ((-1:ℝ)^n/2)) :=
  convergence fun _ hr => recess_close n hr

@[simp] theorem amp_zero (r : ℝ) : amp 0 r = r⁻¹ := by simp [amp]
theorem amp_one (hr : 0 < r) : amp 1 r = r := by
  rw [amp,pow_one,sq,mul_div_cancel_right₀ _ hr.ne']

theorem det_scale (hr : 0 < r) :
    ai 0 (r^4)*bi 1 (r^4) - ai 1 (r^4)*bi 0 (r^4) =
      recess 0 r*grow 1 r - recess 1 r*grow 0 r := by
  rw [ai_scale (by decide : 0 ≤ 1) hr,bi_scale le_rfl hr,ai_scale le_rfl hr,
    bi_scale (by decide : 0 ≤ 1) hr,amp_zero,amp_one hr,Real.exp_neg]
  have he := Real.exp_pos (arc r)
  field_simp

/-- Our two real columns have determinant one at every real argument. -/
theorem wronskian (x : ℝ) : ai 0 x * bi 1 x - ai 1 x * bi 0 x = 1 := by
  have hh := ((recess_limit 0).mul (grow_limit 1)).sub ((recess_limit 1).mul (grow_limit 0))
  have ht : Tendsto (fun _ : ℝ => ai 0 x * bi 1 x - ai 1 x * bi 0 x) atTop
      (𝓝 ((-1:ℝ)^0/2*1-(-1)^1/2*1)) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (det_scale hr).symm.trans (ai_equation.wronskian bi_equation _ _)
  norm_num at ht
  exact ht

end Airy
end ReturnLaws
