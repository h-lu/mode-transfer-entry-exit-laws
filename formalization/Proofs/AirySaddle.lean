module

public import Statement
public import Proofs.AiryProfile

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Scaling the cubic at a real or imaginary critical point -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex
variable {R : ℂ}
def reduced (n : ℕ) (c d : ℂ) (h : ℝ) :=
  c^n * term₀ c d h + (n:ℂ)*h * term₁ c d h

def amp (n : ℕ) (r : ℝ) := (r^2)^n / r
def arc (r : ℝ) := 2*r^6/3

theorem saddle_exponent (hx : (x:ℂ) = c^2 * (r:ℂ)^4) (hr : 0 < r) (d : ℂ) (t : ℝ) :
    cubic x (line (c*(r:ℂ)^2) d (r⁻¹*t)) =
      -c^3 * arc r + (-(width c d)*(t:ℂ)^2 + shift (cube d) (r⁻¹^3) t) := by
  have hv : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold cubic line arc width shift cube
  rw [hx]
  push_cast
  field_simp
  ring

theorem saddle_kernel (hx : (x:ℂ) = c^2 * (r:ℂ)^4) (hr : 0 < r)
    (hn : n ≤ 1) (d : ℂ) (t : ℝ) :
    d * atom n x (line (c*(r:ℂ)^2) d (r⁻¹*t)) =
    ((r:ℂ)^2)^n * exp (-c^3 * arc r) *
      (c^n * d * jet (width c d) (cube d) 0 (r⁻¹^3) t +
        (n:ℂ) * (↑(r⁻¹^3):ℂ) * d^2 * jet (width c d) (cube d) 1 (r⁻¹^3) t) := by
  have hv : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [atom,saddle_exponent hx hr,exp_add,exp_add]
  unfold jet base line
  interval_cases n <;> push_cast <;> field_simp
  ring

theorem Saddle.ray_eq (hs : Saddle c d R) (hx : (x:ℂ) = c^2 * (r:ℂ)^4)
    (hr : 0 < r) (hn : n ≤ 1) :
    ray n x (c*(r:ℂ)^2) d =
      amp n r * exp (-c^3 * arc r) * reduced n c d (r⁻¹^3) := by
  let F := fun t => d * atom n x (line (c*(r:ℂ)^2) d t)
  have hv := integral_comp_mul_left_Ioi' F 0 (inv_pos.mpr hr)
  rw [mul_zero,real_smul] at hv
  have hi : 0 < (Airy.width c d).re := hs.width
  have ht : 0 ≤ r⁻¹^3 := by positivity
  have h₀ := jet_int hi hs.damping 0 ht
  have h₁ := jet_int hi hs.damping 1 ht
  unfold ray
  rw [← hv]
  unfold F
  simp_rw [saddle_kernel hx hr hn]
  rw [integral_const_mul,integral_add (h₀.const_mul _) (h₁.const_mul _),
    integral_const_mul,integral_const_mul]
  unfold amp reduced term₀ term₁ profile
  push_cast
  ring

end Airy
end ReturnLaws
