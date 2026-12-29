module

public import Statement
public import Proofs.ContactPower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform signed relative correction for the selected power root -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {q y H : ℝ}

def PowerError (n : ℕ) (K : ℝ) :=
  ∀ y : ℝ, |y-1| ≤ 1 → |y^n - 1 - (n:ℝ)*(y-1)| ≤ K * |y-1|^2

theorem power_error (n : ℕ) : ∃ K > 0, PowerError n K := by
  let g := fun x : ℝ => (1+x)^n - 1 - (n:ℝ)*x
  have hd (x : ℝ) : ContDiffAt ℝ (2:ℕ) g x := by unfold g; fun_prop
  have hc : ContinuousOn (iteratedDeriv 2 g) (Icc (-1) 1) :=
    fun x _ => (cd_iterated (m := 0) (by simpa using hd x)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hz (i) (hi : i < 2) : iteratedDeriv i g 0 = 0 := by
    interval_cases i
    · simp [g]
    rw [iteratedDeriv_one]
    have h := hasDerivAt_id' (𝕜 := ℝ) 0
    simpa [g] using ((((h.const_add 1).fun_pow n).sub_const 1).fun_sub
      (h.const_mul (n:ℝ))).deriv
  have hk := zero_lt_one.trans_le (le_max_left 1 K)
  refine ⟨max 1 K,hk,?_⟩
  intro y hy
  have hm (x) (hx : x ∈ Icc (-1) 1) : |iteratedDeriv 2 g x| ≤ max 1 K :=
    (hK x hx).trans (le_max_right _ _)
  simpa [g] using flat_estimate hk.le (fun x _ => hd x) hz hm
    (Nat.zero_le 2) _ (abs_le.mp hy)

theorem ratio_close (hn : 2 ≤ n) (hs : Even n → 0 ≤ y) (hq : 0 ≤ q)
    (hsmall : 2*q ≤ 1) (hp : |y^n-1| ≤ q*|y|) :
    |y-1| ≤ 2*q := by
  have hn' : n ≠ 0 := by omega
  have hi : |y^n-1| ≤ (1/2)*|y| :=
    hp.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hy : 0 ≤ y := by
    by_contra! hneg
    have ho : Odd n := Nat.not_even_iff_odd.mp fun h => hneg.not_ge (hs h)
    have hpow := ho.pow_neg_iff.mpr hneg
    have he : |y|^n = -y^n := by rw [← abs_pow,abs_of_neg hpow]
    rw [abs_of_neg (show y^n-1 < 0 by linarith only [hpow])] at hi
    rcases le_total |y| 1 with h|h
    · linarith only [h,hpow,hi]
    linarith only [hi,he,le_self_pow₀ h hn',h]
  have h₀ : |y-1| ≤ |y^n-1| := by
    rcases le_total y 1 with h|h
    · have h₁ := pow_le_of_le_one hy h hn'
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h))]
      linarith
    have h₁ := le_self_pow₀ h hn'
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans h₁))]
    linarith
  have h₁ : |y| ≤ 2 := by
    rw [abs_of_nonneg hy] at hi ⊢
    linarith only [h₀,hi,le_abs_self (y-1)]
  exact h₀.trans (hp.trans ((mul_le_mul_of_nonneg_left h₁ hq).trans_eq (mul_comm _ _)))


theorem ratio_eq (he : 0 < e) (hH : P.H δ e ≠ 0) (hs : s ≠ 0)
    (h₀ : P.α n*s^n = -e*P.H δ e) (ht : P.f n δ e t = 0) :
    (t/s)^n - 1 = P.logR n e t / P.H δ e := by
  unfold f at ht
  rw [div_pow]
  apply (mul_left_cancel₀ (mul_ne_zero he.ne' hH))
  rw [mul_sub,mul_one,mul_assoc e _ (P.logR n e t / P.H δ e),mul_div_cancel₀ _ hH]
  rw [show e * P.H δ e = -(P.α n*s^n) from by rw [h₀]; ring,
    neg_mul,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero n hs)]
  linarith only [ht,h₀]

theorem LogData.ratio_bounds (h : P.LogData n T e M) (hH : P.H δ e ≠ 0)
    (hs : s ≠ 0) (h₀ : P.α n*s^n = -e*P.H δ e) (ht : P.Zero n δ T e t)
    (ht' : Even n → 0 ≤ t/s) (hsmall : 2*M*|s/P.H δ e| ≤ 1) :
    |t/s-1| ≤ 2*M*|s/P.H δ e| := by
  have hm := zero_lt_one.trans_le h.large
  rw [mul_assoc] at hsmall ⊢
  apply ratio_close h.order ht' (by positivity) hsmall
  rw [ratio_eq h.small hH hs h₀ ht.2,abs_div,abs_div,abs_div]
  apply (div_le_div_of_nonneg_right (h.log_linear ht.1) (abs_nonneg _)).trans_eq
  have hs' := abs_pos.mpr hs
  have hh := abs_pos.mpr hH
  field_simp

theorem LogData.log_shift (h : P.LogData n T e M) (hs : s ≠ 0)
    (hs' : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) (H : ℝ)
    (hh : |t/s-1| ≤ 2*M*|s/H|) :
    |P.logR n e t/H - P.logR n e s/H| ≤ 2*M^2*(s/H)^2 := by
  have hm := zero_lt_one.trans_le h.large
  have h₀ : |t-s| = |t/s-1| * |s| := by
    rw [← abs_mul,sub_mul,div_mul_cancel₀ t hs,one_mul]
  rw [← sub_div,abs_div]
  refine (div_le_div_of_nonneg_right (h.log_lip hs' ht) (abs_nonneg _)).trans ?_
  rw [h₀]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) hm.le) (abs_nonneg _)).trans_eq ?_
  rw [← sq_abs (s/H),abs_div]
  ring


theorem LogData.correction (h : P.LogData n T e M) (hK : 0 < K) (hk : PowerError n K)
    (hH : P.H δ e ≠ 0) (hs : s ≠ 0) (hs' : s ∈ Icc (-T) T)
    (h₀ : P.α n*s^n = -e*P.H δ e) (ht : P.Zero n δ T e t)
    (ht' : Even n → 0 ≤ t/s) (hsmall : 2*M*|s/P.H δ e| ≤ 1) :
    |t/s-1 - P.logR n e s / ((n:ℝ)*P.H δ e)| ≤
      ((K*(2*M)^2+2*M^2)/(n:ℝ))*(s/P.H δ e)^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.order; omega)
  have hb := h.ratio_bounds hH hs h₀ ht ht' hsmall
  have hl := h.log_shift hs hs' ht.1 _ hb
  have he := (hk _ (hb.trans hsmall)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) hK.le)
  rw [ratio_eq h.small hH hs h₀ ht.2,mul_pow,sq_abs,abs_sub_comm] at he
  rw [div_mul_eq_mul_div,le_div_iff₀' hn,← abs_of_pos hn,← abs_mul]
  rw [abs_of_pos hn,mul_sub,mul_div_assoc',mul_div_mul_left _ _ hn.ne',add_mul,mul_assoc K]
  exact (abs_sub_le _ (P.logR n e t/P.H δ e) _).trans (add_le_add he hl)

end Contact
end ReturnLaws

