module

public import Statement
public import Proofs.AirySolutions

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Real and complex connection estimates on the three branches -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

def growCost (n : ℕ) := gaussianCost n (-1) leftDir rightDir / normalizer
def recessCost (n : ℕ) := gaussianCost n 1 (conj upDir) upDir / (2*normalizer)
def oscCost (n : ℕ) := gaussianCost n I leftDir rightDir / normalizer

theorem grow_close (n : ℕ) (hr : 0 < r) :
    |grow n r - 1| ≤ growCost n / r^6 := by
  have hn := normalizer_pos
  have hh := (abs_re_le_norm _).trans (pair_bound plus_left plus_right n hr)
  rw [sub_re,mul_one,show (-1:ℂ)^n = Complex.ofReal ((-1:ℝ)^n) by push_cast; rfl,
    re_ofReal_mul,ofReal_re] at hh
  have he : (-1:ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  rw [show grow n r - 1 = (-1:ℝ)^n *
        ((pair n (-1) leftDir rightDir r).re - (-1)^n*normalizer) / normalizer by
       rw [grow,mul_sub,← mul_assoc _ _ normalizer,he,one_mul,sub_div,div_self hn.ne'],
    abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hn]
  exact (div_le_div_of_nonneg_right hh hn.le).trans_eq (by unfold growCost; ring)

theorem recess_close (n : ℕ) (hr : 0 < r) :
    |recess n r - (-1:ℝ)^n/2| ≤ recessCost n / r^6 := by
  have hn := normalizer_pos
  have hh := (abs_im_le_norm _).trans (pair_bound minus_left minus_right n hr)
  rw [sub_im,one_pow,one_mul,im_ofReal_mul,I_im,mul_one] at hh
  rw [show recess n r - (-1:ℝ)^n/2 = (-1:ℝ)^n *
        ((pair n 1 (conj upDir) upDir r).im - normalizer) / (2*normalizer) by
       unfold recess; field_simp,
    abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (by positivity : 0 < 2*normalizer)]
  exact (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 2*normalizer)).trans_eq
    (by unfold recessCost; ring)

def unitPhase (r : ℝ) := exp (↑(angle r) * I)

theorem unit_factor (r : ℝ) : unitPhase r = rot r * quarter := by
  rw [unitPhase,angle,ofReal_add,add_mul,exp_add,rot,quarter]

theorem osc_close (n : ℕ) (hr : 0 < r) :
    ‖oscillate n r - (-I)^n * unitPhase r‖ ≤ oscCost n / r^6 := by
  have hn := normalizer_pos
  have hn' : (normalizer:ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have hh := pair_bound osc_left osc_right n hr
  have ht : ‖rot r‖ = 1 := norm_exp_ofReal_mul_I _
  rw [show oscillate n r - (-I)^n * unitPhase r = (-1:ℂ)^n * rot r *
      (pair n I leftDir rightDir r - Complex.I ^ n * (normalizer:ℂ) * quarter) / normalizer by
      rw [oscillate,unit_factor,neg_eq_neg_one_mul I,mul_pow]
      field_simp,
      norm_div,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,ht,one_mul,one_mul,
       norm_real,Real.norm_eq_abs,abs_of_pos hn]
  exact (div_le_div_of_nonneg_right hh hn.le).trans_eq (by unfold oscCost; ring)

end Airy
end ReturnLaws
