module

public import Statement
public import Proofs.AiryControl

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Regularized fourth root and the prescribed endpoint weight -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

def envelope (Q : ℝ → ℝ) (h x : ℝ) := (fourth (Q x) + h)⁻¹

theorem envelope_pos (Q : ℝ → ℝ) (hh : 0 < h) (x : ℝ) : 0 < envelope Q h x :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (fourth_nonneg _) hh)

theorem envelope_cont {U : Set ℝ} (hQ : ContinuousOn Q U) (hh : 0 < h) :
    ContinuousOn (envelope Q h) U :=
  ((fourth_cts.comp_continuousOn hQ).add continuousOn_const).inv₀
    fun _ _ => (add_pos_of_nonneg_of_pos (fourth_nonneg _) hh).ne'

theorem fourth_bound (x : ℝ) (hh : 0 < h) : |x| + h^4 ≤ (fourth x + h)^4 := by
  rw [← fourth_pow x]
  have hr := fourth_nonneg x
  calc
    _ ≤ fourth x ^ 4 + h^4 + (4*fourth x^3*h + 6*fourth x^2*h^2 + 4*fourth x*h^3) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

theorem envelope_le (Q : ℝ → ℝ) (hh : 0 < h) (x : ℝ) :
    envelope Q h x ≤ weight Q (h^6) x := by
  have he : (h^6) ^ (2/3:ℝ) = h^4 := by
    rw [← Real.rpow_natCast_mul hh.le,show (↑(6:ℕ):ℝ)*(2/3:ℝ) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast]
  have hn := add_pos_of_nonneg_of_pos (fourth_nonneg (Q x)) hh
  rw [weight,he,show (-1/4:ℝ) = -(1/4:ℝ) by norm_num,Real.rpow_neg (by positivity)]
  unfold envelope
  apply (inv_le_inv₀ hn (by positivity)).mpr
  exact (Real.rpow_le_rpow (by positivity) (fourth_bound (Q x) hh) (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (by rw [← Real.rpow_natCast_mul hn.le]; norm_num)

theorem weight_pos (Q : ℝ → ℝ) (hh : 0 < h) (x : ℝ) : 0 < weight Q (h^6) x :=
  (envelope_pos Q hh x).trans_le (envelope_le Q hh x)

theorem envelope_square (hh : 0 < h) (hm : 1 ≤ M) (hc : |x| ≤ M*|q|) :
    ((fourth q+h)⁻¹)^2 ≤ M / Real.sqrt (|x|+h^4) := by
  have hf := fourth_nonneg q
  have hp : 0 < M := by linarith
  have hi : |x|+h^4 ≤ M^2 * (fourth q+h)^4 := by
    calc
      _ ≤ M * |q| + M*h^4 := add_le_add hc (le_mul_of_one_le_left (by positivity) hm)
      _ = M * (|q|+h^4) := by ring
      _ ≤ _ := mul_le_mul (by nlinarith) (fourth_bound q hh) (by positivity) (by positivity)
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [mul_pow,← pow_mul]; exact hi⟩

end Airy
end ReturnLaws
