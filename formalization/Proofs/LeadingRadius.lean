module

public import Statement
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Unit-sphere comparison for a signed leading vector -/

theorem sgn_abs {a : ℝ} (ha : a ≠ 0) : |sgn a| = 1 := by
  rcases lt_or_gt_of_ne ha with h|h
  · simp [sgn,Real.sign_of_neg h]
  · simp [sgn,Real.sign_of_pos h]

theorem sgn_mul_abs (a : ℝ) : sgn a * |a| = a := by
  rcases lt_trichotomy a 0 with h|h|h
  · simp [sgn,Real.sign_of_neg h,abs_of_neg h]
  · simp [h]
  · simp [sgn,Real.sign_of_pos h,abs_of_pos h]

theorem sgn_pos_factor {a b : ℝ} (hb : 0 < b) : sgn (a * b) = sgn a := by
  rcases lt_trichotomy a 0 with h|h|h
  · simp [sgn,Real.sign_of_neg h,Real.sign_of_neg (mul_neg_of_neg_of_pos h hb)]
  · simp [h]
  · simp [sgn,Real.sign_of_pos h,Real.sign_of_pos (mul_pos h hb)]

theorem unit_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w z c p : E} {a t : ℝ} (hw : ‖w‖ = 1) (hp : ‖p‖ = 1)
    (ht : t ≤ 1/8) (hz : ‖z‖ ≤ t) (hc : ‖c-p‖ ≤ t) (h : w = z + a • c) :
    |a| ≤ 2 ∧ |(|a|-1)| ≤ 3*t ∧ ‖w - sgn a • p‖ ≤ 6*t := by
  have ht₀ := (norm_nonneg _).trans hz
  have hd : ‖w - a • p‖ ≤ t + |a| * t := by
    rw [h,add_sub_assoc,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add hz (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  have hs := (abs_norm_sub_norm_le w (a • p)).trans hd
  rw [hw,norm_smul,hp,Real.norm_eq_abs,mul_one,abs_sub_comm] at hs
  have h₀ : |a| ≤ 2 := by
    linarith only [(abs_le.mp hs).2,ht,mul_le_mul_of_nonneg_left ht (abs_nonneg a)]
  have hh : |a| * t ≤ 2*t := mul_le_mul_of_nonneg_right h₀ ht₀
  have h₁ := hs.trans (show t + |a| * t ≤ 3*t by linarith)
  refine ⟨h₀,h₁,?_⟩
  have heq : |a - sgn a| ≤ 3*t := by
    by_cases ha : a = 0
    · simp [ha,sgn,ht₀]
    have he : a - sgn a = sgn a * (|a|-1) := by
      rw [mul_sub,mul_one,sgn_mul_abs]
    rwa [he,abs_mul,sgn_abs ha,one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub w (a • p) (sgn a • p)).trans
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,hp,mul_one]
  linarith only [hd,hh,heq]

theorem leading_log {e S D b t : ℝ} (he : 0 < e) (hb : 0 < b)
    (ht : t ≤ 1/10) (h₁ : |b-1| ≤ t)
    (h₂ : |D * (Real.exp (S/e) / b)| ≤ 2)
    (h₃ : |(|D * (Real.exp (S/e) / b)|-1)| ≤ 3*t) :
    |S + e * Real.log (|D|)| ≤ 10*t*e := by
  let a := |D * (Real.exp (S/e)/b)|
  have hm : Real.exp (S/e) * |D| = a*b := by
    unfold a
    rw [abs_mul,abs_of_pos (div_pos (Real.exp_pos _) hb),mul_assoc,
      div_mul_cancel₀ _ hb.ne',mul_comm]
  have hx : |Real.exp (S/e) * |D| - 1| ≤ 5*t := by
    rw [hm,show a*b-1=a*(b-1)+(a-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ a from abs_nonneg _)]
    unfold a
    linarith only [mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num),h₃]
  obtain ⟨hp,hl⟩ := ScaleLimit.log_near (by linarith only [ht] : 5*t ≤ 1/2) hx
  have hD := pos_of_mul_pos_right hp (Real.exp_pos _).le
  rw [Real.log_mul (Real.exp_ne_zero _) hD.ne',Real.log_exp] at hl
  rw [show S + e * Real.log |D| = e * (S/e + Real.log |D|) by
    rw [mul_add,mul_div_cancel₀ _ he.ne'],abs_mul,abs_of_pos he]
  linarith only [mul_le_mul_of_nonneg_left hl he.le]

end ReturnLaws
