module

public import Statement
public import Proofs.AiryCancellation
public import Proofs.AiryBranches

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The real Airy basis and its three exact scaled representations -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

def normalizer := Real.sqrt π
theorem normalizer_pos : 0 < normalizer := Real.sqrt_pos.mpr Real.pi_pos

/-- The n = 0 and n = 1 components are value and derivative, respectively.
The common scaling is chosen so that the real Wronskian is one. -/
def ai (n : ℕ) (x : ℝ) := (-1:ℝ)^n * (contour n x).im / normalizer
def bi (n : ℕ) (x : ℝ) := (-1:ℝ)^n * (contour n x).re / normalizer

theorem projected_solution (P : ℂ →L[ℝ] ℝ) :
    Equation (fun x => P (contour 0 x) / normalizer)
      (fun x => -P (contour 1 x) / normalizer) := by
  have hp := chord_equation left_sector right_sector P
  refine ⟨fun x => (hp.first x).div_const _,fun x => ?_⟩
  rw [← mul_div_assoc]
  exact (hp.second x).div_const _

theorem ai_equation : Equation (ai 0) (ai 1) := by
  unfold ai
  simp only [pow_zero,pow_one,one_mul,neg_one_mul]
  exact projected_solution imCLM

theorem bi_equation : Equation (bi 0) (bi 1) := by
  unfold bi
  simp only [pow_zero,pow_one,one_mul,neg_one_mul]
  exact projected_solution reCLM

def grow (n : ℕ) (r : ℝ) :=
  (-1:ℝ)^n * (pair n (-1) leftDir rightDir r).re / normalizer
def recess (n : ℕ) (r : ℝ) :=
  (-1:ℝ)^n * (pair n 1 (conj upDir) upDir r).im / (2*normalizer)
def rot (r : ℝ) := exp (↑(arc r) * I)
def oscillate (n : ℕ) (r : ℝ) :=
  (-1:ℂ)^n * (rot r * pair n I leftDir rightDir r) / normalizer
def angle (r : ℝ) := arc r + π/4

theorem bi_scale (hn : n ≤ 1) (hr : 0 < r) :
    bi n (r^4) = amp n r * Real.exp (arc r) * grow n r := by
  have hx : ((r^4:ℝ):ℂ) = (-1:ℂ)^2*(r:ℂ)^4 := by norm_num
  rw [bi,contour_shift _ _ ((-1:ℂ)*(r:ℂ)^2),pair_eq plus_left plus_right hx hr hn]
  rw [show -(-1:ℂ)^3 = 1 by norm_num,one_mul,← ofReal_exp,← ofReal_mul,re_ofReal_mul,grow]
  ring

theorem ai_scale (hn : n ≤ 1) (hr : 0 < r) :
    ai n (r^4) = amp n r * Real.exp (-arc r) * recess n r := by
  have hx : ((r^4:ℝ):ℂ) = (1:ℂ)^2*(r:ℂ)^4 := by norm_num
  have hh := contour_vertical n (r^4) (r^2)
  rw [ofReal_pow,← one_mul ((r:ℂ)^2),pair_eq minus_left minus_right hx hr hn,one_pow,
    neg_one_mul,← ofReal_neg,← ofReal_exp,← ofReal_mul] at hh
  have hi := congrArg Complex.im hh
  rw [im_ofReal_mul,im_ofReal_mul] at hi
  norm_num at hi
  unfold ai recess
  rw [show (contour n (r^4)).im = amp n r * Real.exp (-arc r) *
      (pair n 1 (conj upDir) upDir r).im / 2 by linarith only [hi]]
  ring

theorem osc_scale (hn : n ≤ 1) (hr : 0 < r) :
    bi n (-r^4) = amp n r * (oscillate n r).re ∧
    ai n (-r^4) = amp n r * (oscillate n r).im := by
  have hx : ((-r^4:ℝ):ℂ) = Complex.I ^ 2*(r:ℂ)^4 := by simp
  have hh : contour n (-r^4) = amp n r * (rot r * pair n I leftDir rightDir r) := by
    rw [contour_shift _ _ (I*(r:ℂ)^2),pair_eq osc_left osc_right hx hr hn,
      show -(Complex.I ^ 3) = I by rw [pow_succ,I_sq]; ring,mul_comm I,rot,mul_assoc]
  have hv : (-1:ℂ)^n = Complex.ofReal ((-1:ℝ)^n) := by push_cast; rfl
  rw [bi,ai,hh,re_ofReal_mul,im_ofReal_mul,oscillate,hv,div_ofReal_re,div_ofReal_im,
    re_ofReal_mul,im_ofReal_mul]
  constructor <;> ring

end Airy
end ReturnLaws
