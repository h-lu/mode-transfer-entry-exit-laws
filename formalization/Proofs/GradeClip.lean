module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Truncated logarithms including exact zero transmission -/

namespace Graded
variable {C D K η x y z b e : ℝ}

theorem clipped_max (h : 0 < η) (x K : ℝ) :
    clipped η x K = -η * Real.log (max |x| (Real.exp (-K/η))) := by
  have hK : -η * Real.log (Real.exp (-K/η)) = K := by
    rw [Real.log_exp]
    field_simp
  unfold clipped
  split_ifs with hx
  · rw [hx,abs_zero,max_eq_right (Real.exp_pos _).le,hK]
  rcases le_total |x| (Real.exp (-K/η)) with h₁|h₁
  · have ht := mul_le_mul_of_nonpos_left (Real.log_le_log (abs_pos.mpr hx) h₁)
      (neg_nonpos.mpr h.le)
    rw [hK] at ht
    rw [max_eq_right h₁,min_eq_right ht,hK]
  have ht := mul_le_mul_of_nonpos_left (Real.log_le_log (Real.exp_pos _) h₁)
    (neg_nonpos.mpr h.le)
  rw [hK] at ht
  rw [max_eq_left h₁,min_eq_left ht]

theorem clip_log (hc : 0 < C) (hh : 0 < η)
    (h : Comparable C (max |x| (Real.exp (-K/η))) (max |y| (Real.exp (-K/η)))) :
    |clipped η x K - clipped η y K| ≤ Real.log C * η := by
  have hp := (Real.exp_pos (-K/η)).trans_le (le_max_right |x| _)
  have h₁ := Real.log_le_log h.1 h.2.1
  have h₂ := Real.log_le_log hp h.2.2
  rw [Real.log_mul hc.ne' hp.ne'] at h₁
  rw [Real.log_mul hc.ne' h.1.ne'] at h₂
  rw [clipped_max hh,clipped_max hh,← mul_sub,abs_mul,abs_neg,abs_of_pos hh,mul_comm η]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [h₁],
    by linarith only [h₂]⟩) hh.le

theorem max_prod (he : 0 < e) (hd : 0 < D) (hb : Comparable D |b| 1) (z : ℝ) :
    Comparable (1+D) (max |b*z| e) (max |z| e) := by
  rw [abs_mul]
  have hm : 1 ≤ 1+D := le_add_of_nonneg_right hd.le
  have hd' : D ≤ 1+D := le_add_of_nonneg_left zero_le_one
  have hx := mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg z)
  rw [one_mul,mul_assoc] at hx
  have hy := hb.2.2
  rw [mul_one] at hy
  refine ⟨he.trans_le (le_max_right ..),max_le ?_ ?_,max_le ?_ ?_⟩
  · exact hx.trans (mul_le_mul hd' (le_max_left ..) (by positivity) (by positivity))
  · exact (le_mul_of_one_le_left he.le hm).trans (mul_le_mul_of_nonneg_left
      (le_max_right ..) (by positivity))
  · exact mul_le_mul (hy.trans hd') (le_max_left ..) (abs_nonneg _) (by positivity)
  exact (le_mul_of_one_le_left he.le hm).trans (mul_le_mul_of_nonneg_left
    (le_max_right ..) (by positivity))

theorem max_error (he : 0 < e) (hc : 0 < C) (hη : C*η ≤ 1/2)
    (hx : |x-y| ≤ C*(|y| *η + e)) :
    Comparable (2*(1+C)) (max |x| e) (max |y| e) := by
  have h₁ := (abs_sub_abs_le_abs_sub _ _).trans hx
  rw [abs_sub_comm] at hx
  have h₂ := (abs_sub_abs_le_abs_sub _ _).trans hx
  have h₃ := mul_le_mul_of_nonneg_right hη (abs_nonneg y)
  have hu := (le_max_left |x| e)
  have hv := (le_max_right |x| e)
  have hw := (le_max_left |y| e)
  have hz := (le_max_right |y| e)
  have h₄ := mul_le_mul_of_nonneg_left hv hc.le
  have h₅ := mul_le_mul_of_nonneg_left hz hc.le
  refine ⟨he.trans_le hz,max_le ?_ ?_,max_le ?_ ?_⟩
  · linarith only [h₂,h₃,h₄,hu]
  · linarith only [hv,h₄,mul_pos hc he,he]
  · linarith only [h₁,h₃,h₅,hw,hz,mul_pos hc he,he]
  · linarith only [hz,h₅,mul_pos hc he,he]


def logAllowance (C D : ℝ) := Real.log (2*(1+C)) + Real.log (1+D)

theorem logAllowance_nonneg (hc : 0 < C) (hd : 0 < D) : 0 ≤ logAllowance C D :=
  add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))

theorem clipped_error (hh : 0 < η) (hc : 0 < C) (hd : 0 < D) (hη : C*η ≤ 1/2)
    (hb : Comparable D |b| 1) (hx : |x-b*z| ≤ C*(|b*z| * η + Real.exp (-K/η))) :
    |clipped η x K - clipped η z K| ≤ logAllowance C D * η := by
  rw [logAllowance,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (clip_log (by positivity) hh (max_error (Real.exp_pos _) hc hη hx))
    (clip_log (by positivity) hh (max_prod (Real.exp_pos _) hd hb z)))

end Graded
end ReturnLaws
