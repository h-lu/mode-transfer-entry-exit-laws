module

public import Statement
public import Proofs.ContactSimple

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The boundary-layer scale and the first-order slow logarithm -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

theorem zeta_pos (n : ℕ) (he : 0 < e) : 0 < zeta n e := by
  unfold zeta
  positivity

theorem zeta_pow (hn : 2 ≤ n) (he : 0 < e) : (zeta n e)^(n-1) = e := by
  have hn' : 1 ≤ n := by omega
  rw [zeta,← Nat.cast_one (R := ℝ),← Nat.cast_sub hn',Nat.cast_one,one_div,
    Real.rpow_inv_natCast_pow he.le (by omega)]

theorem zeta_pow' (hn : 2 ≤ n) (he : 0 < e) : (zeta n e)^n = e*zeta n e := by
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [pow_succ,zeta_pow hn he]

theorem zeta_zero (hn : 2 ≤ n) : Tendsto (zeta n) (𝓝[>] 0) (𝓝 0) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := one_div_pos.mpr (sub_pos.mpr hn')
  unfold zeta
  simpa only [Real.zero_rpow hp.ne'] using ScaleLimit.id_zero.rpow_const (Or.inr hp.le)

theorem zeta_control (hn : 2 ≤ n) (hT : 0 < T) (L : ℝ) :
    Small fun e => e ≤ zeta n e ∧ zeta n e * L ≤ T := by
  have h := zeta_zero hn
  filter_upwards [h.eventually_lt_const one_pos,
    (h.mul_const L).eventually_lt_const (show 0*L < T by simpa),
    ScaleLimit.pos] with e h₁ h₂ he
  exact ⟨(zeta_pow hn he).symm.trans_le
    (pow_le_of_le_one (zeta_pos n he).le h₁.le (by omega)),h₂.le⟩

theorem order_bound (hn : 2 ≤ n) (ha : 0 < a) (hM : 0 ≤ M)
    (hx : a*|x|^n ≤ M+K*|x|) : |x| ≤ max 1 ((M+K)/a) := by
  rcases le_total |x| 1 with h|h
  · exact h.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀' ha]
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le h)).mp
  rw [mul_assoc,← sq,add_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h hn) ha.le).trans
    (hx.trans (add_le_add (le_mul_of_one_le_right hM h) le_rfl))

namespace LogData
variable (h : P.LogData n T e M)
include h

theorem quadratic (ht : t ∈ Icc (-T) T) :
    |P.logR n e t - deriv (P.logR n e) 0 * t| ≤ M * |t|^2 := by
  let g := P.logR n e
  let q := fun x => g x - deriv g 0 * x
  have hd (x) (hx : x ∈ Icc (-T) T) : ContDiffAt ℝ (2:ℕ) g x :=
    (h.smooth _ hx).of_le (by exact_mod_cast h.order)
  have hq (x) (hx : x ∈ Icc (-T) T) : ContDiffAt ℝ (2:ℕ) q x :=
    (hd _ hx).sub (contDiffAt_const.mul contDiffAt_id)
  have hz (i) (hi : i < 2) : iteratedDeriv i q 0 = 0 := by
    interval_cases i
    · simp [q,g,h.zero]
    rw [iteratedDeriv_one]
    have h' : HasDerivAt q (deriv g 0 - deriv g 0 * 1) 0 :=
      (h.log_deriv h.center).sub ((hasDerivAt_id' _).const_mul _)
    simpa using h'.deriv
  have hb (x) (hx : x ∈ Icc (-T) T) : |iteratedDeriv 2 q x| ≤ M := by
    unfold q
    rw [iteratedDeriv_fun_sub (hd _ hx) (g := fun y => deriv g 0 * y) (by fun_prop),
      iteratedDeriv_const_mul_field,show (fun y : ℝ => y) = (fun y => y^1) by simp,
      iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
    exact h.bound 2 h.order x hx
  simpa [q,g] using flat_estimate (zero_le_one.trans h.large) hq hz hb (Nat.zero_le 2) t ht


theorem first_order (ht : t ∈ Icc (-T) T) :
    |P.logR n e t - P.transport P.b*t| ≤ M * |t|^2 + M*e*|t| := by
  refine (abs_sub_le _ (deriv (P.logR n e) 0*t) _).trans (add_le_add (h.quadratic ht) ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right h.slope (abs_nonneg _)

theorem level_scale (z : ℝ) :
    -P.level n e (zeta n e*z) / zeta n e =
      P.α n*z^n + P.logR n e (zeta n e*z)/zeta n e := by
  have hw := zeta_pos n h.small
  have he := h.small
  rw [level,mul_pow,zeta_pow' h.order he]
  field_simp
  ring

theorem critical_error (he : e ≤ zeta n e) (hr : zeta n e*L ≤ T)
    (hz : z ∈ Icc (-L) L) :
    |-P.level n e (zeta n e*z)/zeta n e - P.critical n z| ≤ (M*L^2 + M*L)*zeta n e := by
  have hw := zeta_pos n h.small
  have hm := zero_lt_one.trans_le h.large
  have hz' : |zeta n e*z| ≤ zeta n e * L := by
    rw [abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) hw.le
  rw [h.level_scale,critical,add_sub_add_left_eq_sub,
    div_sub' hw.ne',abs_div,abs_of_pos hw,div_le_iff₀ hw]
  rw [show zeta n e*(P.transport P.b*z) = P.transport P.b*(zeta n e*z) by ring]
  refine (h.first_order (scaled_mem hw hr hz)).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz' 2) hm.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left he hm.le) hz' (abs_nonneg _)
      (mul_pos hm hw).le)).trans_eq (by ring)

end LogData
end Contact
end ReturnLaws

