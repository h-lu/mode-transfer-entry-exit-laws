module

public import Statement
public import Proofs.ContactRescale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Localization of true roots and roots of the scaled jet polynomial -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

def cutoff (P : Contact d) (n : ℕ) := max 1 ((n:ℝ)/(|P.α n|/2))

theorem cutoff_pos (P : Contact d) (n : ℕ) : 0 < P.cutoff n :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem lower_large {c : ℕ → ℝ} (hc : ∀ i < n, |c i| ≤ 1) (hz : 1 ≤ |z|) :
    |lower n c z| ≤ (n:ℝ) * |z|^(n-1) := by
  rw [lower]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show ∑ _i ∈ Finset.range n, |z|^(n-1) ≤ (n:ℝ)*|z|^(n-1) by simp)
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (hc i hi')).trans
    (pow_le_pow_right₀ hz (by omega))

theorem Regular.poly_bound (h : P.Regular n) (he : 0 < e) (hR : 0 < P.radius n δ e)
    (hz : |P.jetPoly n δ e z| ≤ |P.α n|/2 * |z|^n) : |z| ≤ P.cutoff n := by
  rcases le_total |z| 1 with h₁|h₁
  · exact h₁.trans (le_max_left _ _)
  have hh := lower_large (n := n) (c := P.coef n δ e) (fun _ hi => P.coef_le he hR hi) h₁
  have h₂ : |P.α n| * |z|^n ≤ |P.jetPoly n δ e z| + |lower n (P.coef n δ e) z| := by
    rw [← abs_pow,← abs_mul]
    simpa only [P.offset_eq,add_sub_cancel_right] using
      abs_sub (P.jetPoly n δ e z) (lower n (P.coef n δ e) z)
  have h₃ : |P.α n|/2 * |z|^n ≤ (n:ℝ)*|z|^(n-1) := by linarith only [hz,h₂,hh]
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀' (half_pos (abs_pos.mpr h.leading))]
  apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le h₁) (n-1))).mp
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (show 1 ≤ n by have := h.order; omega)]
  exact h₃

theorem Regular.poly_zero (h : P.Regular n) (he : 0 < e) (hR : 0 < P.radius n δ e)
    (hz : P.jetPoly n δ e z = 0) : |z| ≤ P.cutoff n :=
  h.poly_bound he hR (by rw [hz,abs_zero]; positivity)

theorem radius_vanish (P : Contact d) (he : 0 < e) (hR : P.radius n δ e = 0)
    (hj : j < n) : P.jet n δ e j = 0 := by
  have hv := P.jet_le δ he hj
  rw [hR,zero_pow (Nat.sub_pos_of_lt hj).ne'] at hv
  exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hv he) (abs_nonneg _))


theorem LogData.zero_iff (h : P.LogData n T e M) (hR : P.radius n δ e = 0)
    (he : e*M < |P.α n|) (t : ℝ) : P.Zero n δ T e t ↔ t = 0 := by
  have hv {i} (hi : i < n) := P.radius_vanish h.small hR hi
  have hn : 0 < n := by have := h.order; omega
  constructor
  · intro ht
    have hl : lower n (P.jet n δ e) t = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hv (Finset.mem_range.mp hi),zero_mul]
    have hf := ht.2
    rw [P.split,hl,mul_zero,add_zero] at hf
    have hh := congrArg abs (eq_neg_of_add_eq_zero_left hf)
    rw [abs_neg,abs_mul,abs_pow,abs_mul,abs_of_pos h.small] at hh
    by_contra hne
    exact (mul_lt_mul_of_pos_right he (pow_pos (abs_pos.mpr hne) n)).not_ge
      (hh.trans_le (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.tail_small δ ht.1) h.small.le))
  rintro rfl
  have h₀ : P.H δ e = 0 := by simpa [jet] using hv hn
  exact ⟨h.center,by simp [f,h₀,h.zero,zero_pow hn.ne']⟩

theorem Regular.localize (h : P.Regular n) (hg : P.LogData n T e M)
    (he : e*M < |P.α n|/2) (hR : 0 < P.radius n δ e)
    (ht : P.Zero n δ T e t) :
    |t| ≤ P.cutoff n * P.radius n δ e ∧
    |P.jetPoly n δ e (t/P.radius n δ e)| ≤ M*(P.cutoff n)^n*e := by
  let R := P.radius n δ e
  have hr : R*(t/R) = t := mul_div_cancel₀ _ hR.ne'
  have hs := hg.residue_small hR (z := t/R)
    (show R*(t/R) ∈ Icc (-T) T by rw [hr]; exact ht.1)
  unfold residue at hs
  rw [show P.radius n δ e * (t/R) = t from hr,ht.2,zero_div,zero_sub,abs_neg] at hs
  have hz := h.poly_bound hg.small hR (hs.trans
    (mul_le_mul_of_nonneg_right he.le (by positivity)))
  constructor
  · rw [abs_div,abs_of_pos hR] at hz
    exact (div_le_iff₀ hR).mp hz
  rw [mul_comm _ e,← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hz _) (mul_pos hg.small (zero_lt_one.trans_le hg.large)).le)

theorem Regular.localization (h : P.Regular n) (hc : P.Controlled) (δ : ℝ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) :
    ∃ B > 0, ∀ C ≥ B, Small fun e => P.Localization n δ T e C := by
  obtain ⟨M,hM,hg⟩ := h.log_data hc hT ht
  have h₀ := abs_pos.mpr h.leading
  have hn : 0 < n := by have := h.order; omega
  refine ⟨max (P.cutoff n) (M*(P.cutoff n)^n),
    (P.cutoff_pos n).trans_le (le_max_left _ _),?_⟩
  intro C hC
  filter_upwards [hg,ScaleLimit.mul_small M (half_pos h₀)] with e he hme
  rw [mul_comm] at hme
  refine ⟨P.radius_nonneg _ hn he.small,fun hr => he.zero_iff hr
    (hme.trans (half_lt_self h₀)),?_⟩
  intro hr t hz
  obtain ⟨h₁,h₂⟩ := h.localize he hme hr hz
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hr.le),
    h₂.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) he.small.le)⟩

end Contact
end ReturnLaws

