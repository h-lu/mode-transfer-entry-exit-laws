module

public import Statement
public import Proofs.Model

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrating the bound away from a crossing -/

namespace FiniteOrder
variable {r : ℕ} {a b e c d x H : ℝ}

theorem inverse_square (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1/x^2) = 1/a - 1/b := by
  have hn : (0:ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have h := integral_zpow (n := -2) (Or.inr ⟨by decide,hn⟩)
  norm_num [zpow_neg] at h
  simp only [one_div]
  exact h.trans (by ring)

theorem far_power (hr : 2 ≤ r) (hc : 0 < c) (hh : 0 < H) (hx : H ≤ x) :
    H^(r+1)/(c*x^r) ≤ H^3/c * (1/x^2) := by
  have hp := hh.trans_le hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_right_comm, pow_add H (2+1),pow_add x 2]
  apply (div_le_iff₀ (by positivity : 0 < c*(x^2*x^m))).mpr
  calc
    _ ≤ H^3*x^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hx m) (by positivity)
    _ = _ := by field_simp

theorem far_higher (hr : 2 ≤ r) (hc : 0 < c) (hh : 0 < H) (hd : H ≤ d) :
    (∫ x in H..d, H^(r+1)/(c*x^r)) ≤ H^2/c := by
  have hp := hh.trans_le hd
  have hnn (x) (hx : x ∈ Icc H d) : x ≠ 0 := (hh.trans_le hx.1).ne'
  have cd : ContinuousOn (fun x => H^(r+1)/(c*x^r)) (Icc H d) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow _))
      (fun _ hx => mul_ne_zero hc.ne' (pow_ne_zero _ (hnn _ hx)))
  have ce : ContinuousOn (fun x => 1/x^2) (Icc H d) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun _ hx => pow_ne_zero _ (hnn _ hx))
  calc
    _ ≤ ∫ x in H..d, H^3/c * (1/x^2) :=
      intervalIntegral.integral_mono_on hd (cd.intervalIntegrable_of_Icc hd)
        ((ce.intervalIntegrable_of_Icc hd).const_mul _) (fun _ hx => far_power hr hc hh hx.1)
    _ = H^2/c - H^3/c * (1/d) := by
      rw [intervalIntegral.integral_const_mul,inverse_square hh hd]
      field_simp
    _ ≤ _ := sub_le_self _ (by positivity)

theorem far_first (he : 0 < e) (_hc : 0 < c) (hd : lengthScale 1 e ≤ d) :
    (∫ x in lengthScale 1 e..d, e/(c*x^1)) =
      (lengthScale 1 e)^2 / c * (Real.log d + logScale e / 2) := by
  have hh := length_pos 1 he
  have hn : 0 ∉ uIcc (lengthScale 1 e) d := by
    rw [uIcc_of_le hd]
    exact fun h => hh.not_ge h.1
  simp_rw [pow_one,div_mul_eq_div_div,div_eq_mul_inv _ (_ : ℝ)]
  rw [intervalIntegral.integral_const_mul,integral_inv hn,Real.log_div (hh.trans_le hd).ne' hh.ne',
    length_log 1 he,show lengthScale 1 e ^ 2 = e from length_pow 1 he]
  norm_num [div_eq_mul_inv]

theorem far_integral (hr : 1 ≤ r) (he : 0 < e) (hc : 0 < c)
    (hl : 1 ≤ logScale e) (hd : lengthScale r e ≤ d) (hd' : d ≤ b-a) :
    (∫ x in lengthScale r e..d, e/(c*x^r)) ≤
      ((b-a+1)/c) * lengthScale r e ^2 * logFactor r e := by
  have hh := length_pos r he
  have hp := hh.trans_le hd
  have hab := hp.trans_le hd'
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [far_first he hc hd,logFactor,ite_eq_left rfl]
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : Real.log d + logScale e / 2 ≤ (b-a+1) * logScale e := by
      nlinarith [mul_le_mul_of_nonneg_left hl hab.le]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (lengthScale 1 e)^2/c)).trans_eq
      (by ring)
  rw [logFactor,ite_eq_right h.ne',mul_one]
  calc
    _ = ∫ x in lengthScale r e..d, lengthScale r e ^ (r+1) / (c*x^r) := by rw [length_pow r he]
    _ ≤ _ := (far_higher h hc hh hd).trans (by
      rw [div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by linarith))

end FiniteOrder
end ReturnLaws
