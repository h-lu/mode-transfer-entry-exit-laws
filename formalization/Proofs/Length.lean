module

public import Statement
public import Proofs.FiniteType

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The length and logarithmic factors -/

variable {r p : ℕ} {e : ℝ}

theorem logScale_eq (e : ℝ) : logScale e = -Real.log e := by
  rw [logScale,one_div,Real.log_inv]

theorem logScale_tendsto : Tendsto logScale (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-b))]
    with e he
  rw [logScale_eq]
  exact le_neg.mpr he

theorem length_pos (r : ℕ) (he : 0 < e) : 0 < lengthScale r e :=
  Real.rpow_pos_of_pos he _

theorem length_pow (r : ℕ) (he : 0 < e) : lengthScale r e ^ (r+1) = e := by
  unfold lengthScale
  rw [← Real.rpow_mul_natCast he.le,Nat.cast_succ,one_div,inv_mul_cancel₀ (by positivity),
    Real.rpow_one]

theorem length_pow_mul (r : ℕ) (he : 0 < e) : lengthScale r e ^ r * lengthScale r e = e := by
  rw [← pow_succ,length_pow r he]

theorem length_log (r : ℕ) (he : 0 < e) :
    Real.log (lengthScale r e) = -(logScale e / ((r:ℝ)+1)) := by
  rw [lengthScale,Real.log_rpow he,logScale_eq]
  ring

theorem length_small (r : ℕ) : Tendsto (lengthScale r) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 (1/((r:ℝ)+1)) (Or.inr (by positivity))).tendsto
  rw [Real.zero_rpow (by positivity)] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem length_log_small (r : ℕ) :
    Tendsto (fun e => lengthScale r e * logScale e) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : (0:ℝ) < 1/((r:ℝ)+1))).neg
  simpa only [lengthScale,logScale_eq,mul_neg,neg_zero,mul_comm (Real.log _)] using h

def logFactor (r : ℕ) (e : ℝ) : ℝ := if r = 1 then logScale e else 1

theorem logFactor_ge (r : ℕ) (he : 1 ≤ logScale e) : 1 ≤ logFactor r e := by
  unfold logFactor
  split
  · exact he
  · exact le_rfl

theorem jump_as_scale (r : ℕ) (e : ℝ) (p : ℕ) :
    jumpScale r e p = widthScale (lengthScale r e) (lengthScale r e ^2 * logFactor r e) p := by
  rw [widthScale,mul_pow,← pow_mul,← mul_assoc,← pow_add,Nat.mod_add_div]
  rfl

theorem jump_nonneg (r : ℕ) (he : 0 < e) (hl : 1 ≤ logScale e) (p : ℕ) :
    0 ≤ jumpScale r e p := by
  rw [jump_as_scale]
  exact scale_nonneg (length_pos _ he).le
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans (logFactor_ge _ hl))) _

theorem jump_ratio (r : ℕ) (he : 0 < e) (hl : 1 ≤ logScale e) (p : ℕ) :
    jumpScale r e (p+1) ≤ lengthScale r e * logScale e * jumpScale r e p := by
  have hp := length_pos r he
  have hL := zero_le_one.trans (logFactor_ge r hl)
  rw [jump_as_scale,jump_as_scale]
  apply scale_ratio hp.le (mul_nonneg (sq_nonneg _) hL) (le_mul_of_one_le_right hp.le hl)
  rw [mul_right_comm _ (logScale e),← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold logFactor
  split
  · exact le_rfl
  · exact hl

end ReturnLaws
