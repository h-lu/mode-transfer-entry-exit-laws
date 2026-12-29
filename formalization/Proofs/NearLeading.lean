module

public import Statement
public import Proofs.Leading
public import Proofs.ExpRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Nonvanishing on bounded scaled frequency windows -/

namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}
variable {β L ξ h K : ℝ} {w : ℂ}

def correctionK (M c : ℝ) := hK M * mass c 1 + M * (2*M)/6 * mass c 3

def correction (D : Oscillation) (ξ : ℝ) :=
  deriv D.H 0 * D.moment ξ 1 - D.H 0 * iteratedDeriv 2 D.g 0 / 6 * D.moment ξ 3

theorem Hyp.correction_le (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hc : 0 < c) (ξ : ℝ) :
    ‖D.correction ξ‖ ≤ correctionK M c := by
  obtain ⟨h₁,_,h₂⟩ := hd.g_deriv hu hv
  have h₀ : ‖D.H 0‖ ≤ M := by rw [H_zero]; exact (hd.direct 1 0).bound (center hu hv)
  unfold correction correctionK
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_div,norm_mul,show ‖(6:ℂ)‖ = 6 by norm_num]
  apply add_le_add
  · exact mul_le_mul (hd.H_deriv_bound hu hv) (moment_le hc h₁ _ _)
      (norm_nonneg _) (hK_pos hm).le
  · exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul h₀ h₂ (norm_nonneg _) hm.le) (by norm_num))
      (moment_le hc h₁ _ _) (norm_nonneg _) (by positivity)

theorem Hyp.first_moment_err (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hc : 0 < c) (hh : 0 < h) (hy : ‖y‖ = 1) (ξ : ℝ) :
    ‖D.nearValue h ξ * y - ↑h * (D.H 0 * D.moment ξ 0) * y‖ ≤ correctionK M c * h^2 := by
  rw [nearValue,← sub_mul,← mul_sub,add_sub_cancel_left]
  rw [norm_mul,hy,mul_one,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hh]
  rw [show correctionK M c * h^2 = h * (h * correctionK M c) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hd.correction_le hu hv hm hc ξ) hh.le) hh.le


theorem Hyp.bounded_frequency (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hc : 0 < c) (hβ : 0 < β) (hh : 0 < h) (hy : ‖y‖ = 1)
    (hl : h * logScale e ≤ 1) (hk : 0 < K)
    (hsmall : (K + correctionK M c) * h ≤ β * floorMoment M c L / 2)
    (hw : ‖w - D.nearValue h ξ * y‖ ≤ K * h^3 * logScale e)
    (hξ : |ξ| ≤ L) (hb : β ≤ ‖D.b 1 0 0‖) :
    Comparable (Leading.factor (β * floorMoment M c L) (M * mass c 0)) ‖w‖ h := by
  obtain ⟨h₁,h₂,_⟩ := hd.g_deriv hu hv
  have hp := floorMoment_pos M c L
  let z := ↑h * (D.H 0 * D.moment ξ 0) * y
  have hz : ‖z‖ = (‖D.b 1 0 0‖ * ‖D.moment ξ 0‖) * h := by
    simp only [z,norm_mul,hy,mul_one,H_zero,norm_real,Real.norm_eq_abs,abs_of_pos hh]
    ring
  refine Leading.bound (z := z) (mul_pos hβ hp) hh ?_ ?_ ?_ hsmall
  · rw [hz]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb (moment_lower hc h₁ h₂ hξ) hp.le (norm_nonneg _)) hh.le
  · rw [hz]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((hd.direct _ _).bound (center hu hv))
      (moment_le hc h₁ ξ 0) (norm_nonneg _) hm.le) hh.le
  · apply (norm_sub_le_norm_sub_add_norm_sub w (D.nearValue h ξ * y) z).trans
    apply (add_le_add hw (hd.first_moment_err hu hv hm hc hh hy ξ)).trans
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K*h^2)]

end Oscillation
end ReturnLaws
