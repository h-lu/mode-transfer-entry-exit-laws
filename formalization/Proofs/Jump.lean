module

public import Statement
public import Proofs.Directed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Counting all valid words under finite type -/
namespace FiniteOrder
variable {n k p r N : ℕ} {D : Blocks n k} {a b e M c s t C : ℝ}

theorem jump_single (he : 0 < e) (hl : 1 ≤ logScale e) (r p : ℕ) :
    lengthScale r e * jumpScale r e p ≤ jumpScale r e (p+1) := by
  have hw := length_pos r he
  have hL := logFactor_ge r hl
  rw [jump_as_scale,jump_as_scale]
  have hB := mul_nonneg (sq_nonneg (lengthScale r e)) (zero_le_one.trans hL)
  simpa only [one_mul] using scale_mul_width hw.le hB le_rfl
    (by rw [one_mul]; exact le_mul_of_one_le_right (sq_nonneg _) hL) p

theorem jump_double (r : ℕ) (e : ℝ) (p : ℕ) :
    (lengthScale r e ^ 2 * logFactor r e) * jumpScale r e p = jumpScale r e (p+2) := by
  rw [jump_as_scale,jump_as_scale,scale_step,mul_comm]

theorem jump_recur (hab : a ≤ b) (hc : 0 < c) (he : 0 < e) (hl : 1 ≤ logScale e)
    (hC : 1 ≤ C) (r p : ℕ) :
    endK c * lengthScale r e * (C^p * jumpScale r e p) +
      areaK a b c * (lengthScale r e^2 * logFactor r e) *
        (if p = 0 then 0 else C^(p-1) * jumpScale r e (p-1)) ≤
    (endK c + areaK a b c) * (C^p * jumpScale r e (p+1)) := by
  have h1 := endK_pos hc
  have h2 := areaK_pos hab hc
  have h3 := one_pos.trans_le hC
  rw [add_mul]
  apply add_le_add
  · calc
      _ = endK c * C^p * (lengthScale r e * jumpScale r e p) := by ring
      _ ≤ endK c * C^p * jumpScale r e (p+1) :=
        mul_le_mul_of_nonneg_left (jump_single he hl _ _) (by positivity)
      _ = _ := by rw [mul_assoc]
  cases p with
  | zero =>
    rw [ite_eq_left rfl,mul_zero]
    exact mul_nonneg h2.le (mul_nonneg (by positivity) (jump_nonneg r he hl _))
  | succ p =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
    calc
      _ = areaK a b c * (C^p * ((lengthScale r e ^ 2 * logFactor r e) * jumpScale r e p)) := by ring
      _ ≤ _ := by
        rw [jump_double]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hC (by omega)) (jump_nonneg r he hl _)) h2.le

def stepK (a b c : ℝ) (N : ℕ) := 1 + (N:ℝ) * (endK c + areaK a b c)

theorem stepK_ge (hab : a ≤ b) (hc : 0 < c) (N : ℕ) : 1 ≤ stepK a b c N :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (endK_pos hc).le (areaK_pos hab hc).le))

theorem cost_bound (hd : D.Bounded a b M M) (hr : 1 ≤ r) (hc : 0 < c)
    (he : 0 < e) (hl : 1 ≤ logScale e) (hs : s ∈ Icc a b)
    (hu : uniform D r c N a b) (p : ℕ) :
    pathBound D e s b p (stepK a b c N ^ p * jumpScale r e p) := by
  let C := stepK a b c N
  have hab := hs.1.trans hs.2
  have hC : 1 ≤ C := stepK_ge hab hc N
  have hn (j : ℕ) : 0 ≤ C^j * jumpScale r e j :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (jump_nonneg r he hl j)
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero =>
      intro t ht f _
      rw [cost,pow_zero,jump_as_scale,scale_zero,mul_one]
      exact discount_le_one he ht.1 (fun _ _ => D.gap_nonneg _ _)
    | succ p =>
      let prev := if p = 0 then 0 else C^(p-1) * jumpScale r e (p-1)
      have hp : 0 ≤ prev := by unfold prev; split; exact le_rfl; exact hn _
      have hpr : ∀ q, p = q+1 → pathBound D e s b q prev := by
        rintro q rfl
        unfold prev
        rw [ite_eq_right (Nat.succ_ne_zero q),Nat.succ_sub_one]
        exact ih q (by omega)
      intro t ht f hf
      apply (full_step hd hr hc he hl hs hu (hn p) hp (ih p (by omega)) hpr t ht f hf).trans
      apply (mul_le_mul_of_nonneg_left (jump_recur hab hc he hl hC r p)
        (Nat.cast_nonneg N)).trans
      rw [← mul_assoc,pow_succ',mul_assoc (stepK _ _ _ _)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (jump_nonneg _ he hl _))


def sumK (k N : ℕ) (a b c M : ℝ) := max 1 (Blocks.countK k a b M * stepK a b c N)

theorem sumK_pos (k N : ℕ) (a b c M : ℝ) : 0 < sumK k N a b c M :=
  one_pos.trans_le (le_max_left _ _)

theorem mass_bound (hd : D.Bounded a b M M) (hr : 1 ≤ r) (hc : 0 < c)
    (hM : 0 < M) (he : 0 < e) (hl : 1 ≤ logScale e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hu : uniform D r c N a b) (p : ℕ) :
    D.mass e p t s ≤ sumK k N a b c M ^ (p+1) * jumpScale r e p := by
  have h1 := Blocks.countK_pos hd.1 a b M
  have h2 := stepK_ge (hs.1.trans hs.2) hc N
  have h3 := one_pos.trans_le h2
  have h4 := jump_nonneg r he hl p
  apply (hd.mass_of_cost hM he hs ⟨hs.1.trans ht.1,ht.2⟩ ht.1 p
    (mul_nonneg (pow_nonneg h3.le _) h4)
    (cost_bound hd hr hc he hl hs hu p t ht)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos h1 h3).le (le_max_right _ _) (p+1)) h4)
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h2 (by omega)) h4) (by positivity)

end FiniteOrder
end ReturnLaws
