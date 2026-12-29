module

public import Statement
public import Proofs.AiryDirections

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The oriented product at the interior point and the exterior prefactor -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

def wave (σ q θ : ℝ) := planeVec (q⁻¹*Real.sin θ) (σ*q*(-Real.cos θ))
def rayVec (σ q : ℝ) := planeVec q⁻¹ (σ*q)

theorem wave_area (hq : 0 < q) (α β : ℝ) :
    area (wave 1 q β) (wave (-1) q α) = -Real.sin (α+β) := by
  simp only [wave,area_apply,fst_planeVec,snd_planeVec,Real.sin_add]
  field_simp
  ring

theorem signed_product (X Y U V : Vec 2) :
    (-plane X Y) * (-plane U V) = area Y U • plane X V := by
  rw [op_neg_mul,op_mul_neg,neg_neg]
  apply ContinuousLinearMap.ext
  intro z
  change plane X Y (plane U V z) = area Y U • plane X V z
  rw [plane_apply,plane_apply,plane_apply,map_smul,smul_eq_mul,smul_smul,mul_comm]

theorem connection_outer (hp : 0 < p) (hr : 0 < r) (t : ℝ) :
    (-t) • plane (rayVec 1 r) (rayVec (-1) p) =
    (2 * Real.sqrt (p^2 / r^2) * t) •
      outer (axis 0 + r^2 • axis 1) ((1/2 : ℝ) • (coordinate 0 + (p^2)⁻¹ • coordinate 1)) := by
  rw [Real.sqrt_div (sq_nonneg p),Real.sqrt_sq hp.le,Real.sqrt_sq hr.le]
  apply ContinuousLinearMap.ext
  intro z
  simp only [smul_apply,plane_apply,rayVec,area_apply,fst_planeVec,snd_planeVec,
    outer,ContinuousLinearMap.smulRight_apply,add_apply,smul_eq_mul]
  apply planeVec_ext <;> simp [map_smul] <;> field_simp <;> ring

theorem connection (hp : 0 < Q a) (hr : 0 < Q b) (hq : 0 < q)
    (ha : α+β = theta Q a b/η + π/2) :
    (-plane (rayVec 1 (fourth (Q b))) (wave 1 q β)) *
      (-plane (wave (-1) q α) (rayVec (-1) (fourth (Q a)))) = bridge Q a b η := by
  rw [signed_product,wave_area hq,ha,Real.sin_add_pi_div_two,
    connection_outer (fourth_pos hp.ne') (fourth_pos hr.ne')]
  have h₁ : fourth (Q a)^2 = Real.sqrt (Q a) := by
    rw [fourth,abs_of_pos hp,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h₂ : fourth (Q b)^2 = Real.sqrt (Q b) := by
    rw [fourth,abs_of_pos hr,Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [h₁,h₂]
  rfl

end Airy
end ReturnLaws
