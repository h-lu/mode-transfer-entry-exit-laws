module

public import Statement
public import Proofs.GapSlope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Scalar and transverse errors with the true right-end amplitude -/

set_option synthInstance.maxHeartbeats 180000
namespace Lyapunov
variable {n : ℕ} {B : ℝ → Op n} {p : ℝ → ℝ} {q : ℝ → Vec n}
    {a b s t x y r d e C K A Q L M : ℝ}
namespace Channel
variable (h : Channel B p q a b e K 1)

include h

theorem right_major (he : e ≤ 1) (hl : cost a b K * e ≤ 1/2)
    (hx : x ∈ Icc a b) :
    |p x| ≤ 3 * weight K e a |p b| ‖q a‖ x := by
  have ht : Tendsto (fun c => 3 * weight K e a c ‖q a‖ x) (𝓝[>] |p b|)
      (𝓝 (3 * weight K e a |p b| ‖q a‖ x)) :=
    ((continuous_const (y := (3:ℝ))).mul (continuous_id.add continuous_const)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c (hc : |p b| < c)
  exact h.majorize he hl ((abs_nonneg _).trans_lt hc) hc.le
    ⟨norm_nonneg _,.inl ⟨rfl,le_rfl⟩⟩ x hx

theorem right_slow (he : e ≤ 1) (hl : cost a b K * e ≤ 1/2) :
    |p a - p b| ≤ cost a b K*4*e*(|p b| + ‖q a‖) := by
  have hh := h.slow_bound he (abs_nonneg _)
    (show Source q a b 1 ‖q a‖ from ⟨norm_nonneg _,.inl ⟨rfl,le_rfl⟩⟩)
    (show (0:ℝ) ≤ 3 by norm_num) (fun x => h.right_major he hl)
    (left_mem_Icc.mpr h.span)
  simpa only [show (1:ℝ)+3 = 4 by norm_num,weight,tail,sub_self,mul_zero,zero_div,
    Real.exp_zero,mul_one] using hh

theorem right_fast (he : e ≤ 1) (hl : cost a b K * e ≤ 1/2) :
    ‖q b‖ ≤ K*‖q a‖*tail K e a b +
      gain K*e*(K*3*(|p b|+‖q a‖*tail K e a b)) := by
  exact h.fast_bound (abs_nonneg _) ⟨norm_nonneg _,.inl ⟨rfl,le_rfl⟩⟩
    (show (0:ℝ) ≤ 3 by norm_num) (fun x => h.right_major he hl)
    (right_mem_Icc.mpr h.span)

theorem right_bound (he : e ≤ 1) (hl : cost a b K * e ≤ 1/8) :
    |p b| ≤ 2*(|p a|+‖q a‖) := by
  have hs := h.right_slow he (by linarith)
  have hh := mul_le_mul_of_nonneg_right hl
    (add_nonneg (abs_nonneg (p b)) (norm_nonneg (q a)))
  have hp := abs_add_le (p b - p a) (p a)
  rw [sub_add_cancel,abs_sub_comm] at hp
  linarith only [hp,hs,hh,norm_nonneg (q a)]

theorem scalar_err (he : e ≤ 1) (hl : cost a b K * e ≤ 1/8) (hc : cost a b K ≤ C) :
    |p b - p a| ≤ (12*C)*e*(|p a|+‖q a‖) := by
  have hh : |p b| + ‖q a‖ ≤ 3*(|p a|+‖q a‖) := by
    linarith only [h.right_bound he hl,abs_nonneg (p a)]
  have hp := h.small
  have hk := cost_pos h.span h.pos
  rw [abs_sub_comm]
  apply (h.right_slow he (by linarith)).trans
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  exact (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ 12*e*(|p a|+‖q a‖))).trans_eq' (by ring) |>.trans_eq (by ring)

omit h in
def side (K : ℝ) := K + gain K*(K*3)

omit h in
theorem side_pos (hk : 0 < K) : 0 < side K := by
  unfold side
  have := gain_pos hk
  positivity

theorem relative_err (he : e ≤ 1) (hl : cost a b K * e ≤ 1/2) :
    ‖q b‖ ≤ side K * (e*|p b| + tail K e a b * ‖q a‖) := by
  have hk := h.pos
  have hp := h.small
  have hg := gain_pos hk
  have ht := tail_pos K e a b
  apply (h.right_fast he hl).trans
  unfold side
  linarith only [show 0 ≤ K*e*|p b| by positivity,
    mul_le_mul_of_nonneg_left he
    (show 0 ≤ gain K*(K*3)*‖q a‖*tail K e a b by positivity)]

theorem side_err (he : e ≤ 1) (hl : cost a b K * e ≤ 1/8) :
    ‖q b‖ ≤ side K * (e*(2*(|p a|+‖q a‖)) + tail K e a b * ‖q a‖) :=
  (h.relative_err he (by linarith)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (h.right_bound he hl) h.small.le) _)
      (side_pos h.pos).le)

end Channel
end Lyapunov
end ReturnLaws
