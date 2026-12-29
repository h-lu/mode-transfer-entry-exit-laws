module

public import Statement
public import Proofs.AirySaddle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Cancellation of the first correction across a deformed contour -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex
variable {R : ℂ}

def pair (n : ℕ) (c d f : ℂ) (r : ℝ) :=
  reduced n c f (r⁻¹^3) - reduced n c d (r⁻¹^3)

def gaussianCost (n : ℕ) (c d f : ℂ) :=
  ‖c^n‖ * (err₀ c f + err₀ c d) + ‖(n:ℂ)‖ * (err₁ c f + err₁ c d)

theorem saddle_difference (hd : Saddle c d (-R)) (hf : Saddle c f R)
    (n : ℕ) (hh : 0 ≤ h) :
    ‖reduced n c f h - reduced n c d h - c^n * (Real.sqrt π:ℂ) * R‖ ≤
      gaussianCost n c d f * h^2 := by
  have hp : ‖term₀ c f h - term₀ c d h - (Real.sqrt π:ℂ)*R‖ ≤
      (err₀ c f + err₀ c d)*h^2 := by
    rw [add_mul]
    apply le_trans _ (add_le_add (hf.first hh) (hd.first hh))
    exact (congrArg norm (by ring)).trans_le (norm_sub_le ..)
  have hq : ‖term₁ c f h - term₁ c d h‖ ≤ (err₁ c f+err₁ c d)*h := by
    rw [add_mul]
    apply le_trans _ (add_le_add (hf.second hh) (hd.second hh))
    exact (congrArg norm (by ring)).trans_le (norm_sub_le ..)
  have h₀ := mul_le_mul_of_nonneg_left hp (norm_nonneg (c^n))
  have h₁ := mul_le_mul_of_nonneg_left hq (norm_nonneg ((n:ℂ) * h))
  apply le_trans _ ((add_le_add h₀ h₁).trans_eq ?_)
  · rw [← norm_mul,← norm_mul]
    unfold reduced
    exact (congrArg norm (by ring)).trans_le (norm_add_le ..)
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hh,gaussianCost]
  ring

theorem pair_bound (hd : Saddle c d (-R)) (hf : Saddle c f R)
    (n : ℕ) (hr : 0 < r) :
    ‖pair n c d f r - c^n * (Real.sqrt π:ℂ) * R‖ ≤ gaussianCost n c d f / r^6 := by
  exact (saddle_difference hd hf n (by positivity : 0 ≤ r⁻¹^3)).trans_eq (by ring)

theorem pair_eq (hd : Saddle c d (-R)) (hf : Saddle c f R)
    (hx : (x:ℂ) = c^2 * (r:ℂ)^4) (hr : 0 < r) (hn : n ≤ 1) :
    ray n x (c*(r:ℂ)^2) f - ray n x (c*(r:ℂ)^2) d =
      amp n r * exp (-c^3 * arc r) * pair n c d f r := by
  rw [hf.ray_eq hx hr hn,hd.ray_eq hx hr hn,← mul_sub]
  rfl

end Airy
end ReturnLaws
