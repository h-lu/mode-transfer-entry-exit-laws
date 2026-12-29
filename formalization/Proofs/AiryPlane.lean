module

public import Statement
public import Proofs.Scalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two-dimensional area form and rank-one operators -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

def planeVec (u v : ℝ) : Vec 2 := u • axis 0 + v • axis 1

@[simp] theorem fst_planeVec (u v : ℝ) : coordinate 0 (planeVec u v) = u := by simp [planeVec]
@[simp] theorem snd_planeVec (u v : ℝ) : coordinate 1 (planeVec u v) = v := by simp [planeVec]

theorem planeVec_ext {U V : Vec 2} (h0 : coordinate 0 U = coordinate 0 V)
    (h1 : coordinate 1 U = coordinate 1 V) : U = V := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

theorem planeVec_smul (t u v : ℝ) : t • planeVec u v = planeVec (t*u) (t*v) := by
  rw [planeVec,planeVec,smul_add,smul_smul,smul_smul]

theorem planeVec_bound (u v : ℝ) : ‖planeVec u v‖ ≤ |u|+|v| := by
  unfold planeVec
  exact (norm_add_le _ _).trans (by simp [norm_smul])

theorem planeVec_error (u v s t : ℝ) : ‖planeVec u v - planeVec s t‖ ≤ |u-s|+|v-t| := by
  rw [show planeVec u v - planeVec s t = planeVec (u-s) (v-t) by unfold planeVec; module]
  exact planeVec_bound _ _

theorem A_cont {U : Set ℝ} (hc : ContinuousOn Q U) : ContinuousOn (A Q) U :=
  continuousOn_const.add (hc.smul continuousOn_const)

theorem A_planeVec (Q : ℝ → ℝ) (t u v : ℝ) : A Q t (planeVec u v) = planeVec v (Q t*u) := by
  simp [A,outer,ContinuousLinearMap.smulRight_apply,smul_smul,planeVec]

def area (W : Vec 2) : Row 2 :=
  coordinate 1 W • coordinate 0 - coordinate 0 W • coordinate 1

def plane (V W : Vec 2) : Op 2 := outer V (area W)

variable (V W X Y : Vec 2)

theorem area_apply : area W X = coordinate 1 W * coordinate 0 X -
    coordinate 0 W * coordinate 1 X := rfl

theorem plane_apply : plane V W X = area W X • V := rfl

theorem plane_smul (r s : ℝ) : plane (r • V) (s • W) = (r*s) • plane V W := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [smul_apply,plane_apply,area_apply,map_smul,smul_eq_mul]
  module

theorem plane_bound : ‖plane V W‖ ≤ 2 * ‖V‖ * ‖W‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [plane_apply,norm_smul,Real.norm_eq_abs,area_apply]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (norm_nonneg V)).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (‖W‖ * ‖z‖ + ‖W‖ * ‖z‖) * ‖V‖ := by
      gcongr <;> apply coord_le
    _ = _ := by ring

theorem plane_error : ‖plane V W - plane X Y‖ ≤
    2*‖V-X‖*‖W‖ + 2*‖X‖*‖W-Y‖ := by
  have he : plane V W - plane X Y = plane (V-X) W + plane X (W-Y) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [sub_apply,add_apply,plane_apply,
      area_apply,map_sub]
    module
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (plane_bound _ _) (plane_bound _ _))

theorem area_id (ho : area W V = σ) (hs : σ^2 = 1) :
    σ • (area W X • V - area V X • W) = X := by
  have hu : σ * area W V = 1 := by rw [ho,← sq,hs]
  rw [area_apply] at hu
  apply planeVec_ext <;> simp only [map_smul,map_sub,area_apply,smul_eq_mul]
  · linear_combination coordinate 0 X * hu
  · linear_combination coordinate 1 X * hu

end Airy
end ReturnLaws
