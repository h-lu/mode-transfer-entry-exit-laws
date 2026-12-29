module

public import Statement
public import Proofs.AiryJet
public import Proofs.AiryGaussian

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Direction-independent first corrections of both Gaussian moments -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

def total (c : ℂ) (n : ℕ) := ∫ t in Ioi (0:ℝ), density c n t

theorem profile_one (hc : 0 < c.re) (hg : g.re ≤ 0) (hh : 0 ≤ h) :
    ‖profile c g 1 h - (2*c)⁻¹‖ ≤ ‖g‖*h * total c 4 := by
  rw [profile,← odd_one hc,← integral_sub (jet_int hc hg 1 hh) (base_int hc 1),total,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((density_int hc 4).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact jet_one _ hg hh (le_of_lt ht)

theorem profile_zero (hc : 0 < c.re) (hg : g.re ≤ 0) (hh : 0 ≤ h) :
    ‖profile c g 0 h - (∫ t in Ioi (0:ℝ), base c 0 t) - (g*(h:ℂ)) * (2*c^2)⁻¹‖ ≤
      (‖g‖*h)^2 * total c 6 := by
  have hf := jet_int hc hg 0 hh
  have ht := base_int hc 0
  rw [profile,← odd_three hc,← integral_const_mul (g*(h:ℂ)),
    ← integral_sub hf ht,← integral_sub (hf.fun_sub ht) ((base_int hc 3).const_mul _),
    total,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((density_int hc 6).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact jet_zero _ hg hh (le_of_lt ht')

def width (c d : ℂ) := -(c*d^2)
def cube (d : ℂ) := d^3/3
def term₀ (c d : ℂ) (h : ℝ) := d * profile (width c d) (cube d) 0 h
def term₁ (c d : ℂ) (h : ℝ) := d^2 * profile (width c d) (cube d) 1 h
def err₀ (c d : ℂ) := ‖d‖ * ‖cube d‖^2 * total (width c d) 6
def err₁ (c d : ℂ) := ‖d^2‖ * ‖cube d‖ * total (width c d) 4

namespace Saddle
variable {R : ℂ} (hs : Saddle c d R)
include hs

theorem damping : (cube d).re ≤ 0 := by
  rw [cube,div_ofNat_re]
  exact (div_neg_of_neg_of_pos hs.sector (by norm_num : (0:ℝ) < 3)).le

theorem first (hh : 0 ≤ h) :
    ‖term₀ c d h - (Real.sqrt π:ℂ)*R/2 - h/(6*c^2)‖ ≤ err₀ c d * h^2 := by
  have hi : 0 < (Airy.width c d).re := hs.width
  have he := mul_le_mul_of_nonneg_left (profile_zero hi hs.damping hh) (norm_nonneg d)
  rw [← norm_mul,mul_sub,mul_sub] at he
  have hg : d * (∫ t in Ioi (0:ℝ), base (Airy.width c d) 0 t) = (Real.sqrt π:ℂ)*R/2 := by
    simpa only [base,Airy.width,pow_zero,one_mul,neg_neg] using hs.gaussian
  have hx : d * (cube d * (h:ℂ) * (2*(Airy.width c d)^2)⁻¹) = h/(6*c^2) := by
    have hd := hs.nonzero
    have hc := hs.center
    unfold Airy.width cube
    field_simp
    ring
  rw [hg,hx] at he
  exact he.trans_eq (by unfold err₀; ring)

theorem second (hh : 0 ≤ h) :
    ‖term₁ c d h - -(2*c)⁻¹‖ ≤ err₁ c d * h := by
  have hi : 0 < (Airy.width c d).re := hs.width
  have he := mul_le_mul_of_nonneg_left (profile_one hi hs.damping hh) (norm_nonneg (d^2))
  rw [← norm_mul,mul_sub] at he
  have hx : d^2 * (2*Airy.width c d)⁻¹ = -(2*c)⁻¹ := by
    have hd := hs.nonzero
    have hc := hs.center
    unfold Airy.width
    field_simp
  rw [hx] at he
  exact he.trans_eq (by unfold err₁; ring)

end Saddle

end Airy
end ReturnLaws
