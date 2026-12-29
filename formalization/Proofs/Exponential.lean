module

public import Statement
public import Proofs.Length

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Small positive parameters and real exponential comparison -/

namespace ScaleLimit

theorem id_zero : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

theorem pos : Small (fun e => 0 < e) := self_mem_nhdsWithin

theorem mul_small (C : ℝ) {b : ℝ} (hb : 0 < b) : Small fun e => C * e < b :=
  (id_zero.const_mul C).eventually_lt_const (by rwa [mul_zero])

theorem log_small : Tendsto (fun e => e * Real.log e) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one,mul_comm] using
    tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1 from one_pos)

theorem rpow_log_small (p : ℝ) :
    Tendsto (fun e : ℝ => e * Real.log (e ^ p)) (𝓝[>] 0) (𝓝 0) := by
  have h := log_small.const_mul p
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [pos] with e he
  rw [Real.log_rpow he]
  ring

theorem exponential {ξ : ℝ} (hξ : 0 < ξ) (C p : ℝ) :
    Small fun e => C * Real.exp (-ξ/e) < e^p := by
  let A := |C| + 1
  have ha : 0 < A := by unfold A; positivity
  have h := (id_zero.mul_const (Real.log A)).sub (rpow_log_small p)
  rw [zero_mul,sub_zero] at h
  filter_upwards [pos,h.eventually_lt_const hξ] with e he hh
  have h₁ : C ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul ha.ne' (Real.exp_ne_zero _),Real.log_exp]
  field_simp
  linarith

theorem linear {ξ : ℝ} (hξ : 0 < ξ) (C : ℝ) :
    Small fun e => C * Real.exp (-ξ/e) ≤ e := by
  simpa only [Real.rpow_one] using
    (show Small fun e => C * Real.exp (-ξ/e) ≤ e^(1:ℝ) from
      (exponential hξ C 1).mono (fun _ h => h.le))

theorem grows {ξ : ℝ} (hξ : 0 < ξ) (C p : ℝ) :
    Small fun e => C < Real.exp (ξ/e) * e^p := by
  filter_upwards [exponential hξ C p] with e h
  rwa [neg_div,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),mul_comm] at h

theorem log_near {x t : ℝ} (ht : t ≤ 1/2) (hx : |x-1| ≤ t) :
    0 < x ∧ |Real.log x| ≤ 2*t := by
  have ⟨hl,hu⟩ := abs_le.mp hx
  have h₀ : 0 ≤ t := (abs_nonneg _).trans hx
  have hp : 0 < x := by linarith
  refine ⟨hp,abs_le.mpr ⟨?_,by linarith [Real.log_le_sub_one_of_pos hp]⟩⟩
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hi' : x⁻¹ ≤ 2*t+1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith

end ScaleLimit
end ReturnLaws
