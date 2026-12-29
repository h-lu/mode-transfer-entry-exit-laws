module

public import Statement
public import Proofs.Stable

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Weighted comparison for one slow amplitude and a stable complement -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B : ℝ → Op n} {p : ℝ → ℝ} {q : ℝ → Vec n}
variable {a b s t x y r d e C K A Q L M : ℝ}

def tail (K e a t : ℝ) := Real.exp (-decay K * (t-a)/e)
def weight (K e a A Q t : ℝ) := A + Q*tail K e a t

theorem tail_pos (K e a t : ℝ) : 0 < tail K e a t := Real.exp_pos _

theorem weight_pos (hA : 0 < A) (hQ : 0 ≤ Q) (K e a t : ℝ) :
    0 < weight K e a A Q t := add_pos_of_pos_of_nonneg hA (mul_nonneg hQ (tail_pos _ _ _ _).le)

theorem tail_deriv (K e a t : ℝ) :
    HasDerivAt (tail K e a) (-decay K/e * tail K e a t) t := by
  unfold tail
  convert ((((hasDerivAt_id' t).sub_const a).const_mul (-decay K)).div_const e).exp using 1
  ring

theorem weight_deriv (K e a A Q t : ℝ) :
    HasDerivAt (weight K e a A Q) (Q*(-decay K/e * tail K e a t)) t :=
  ((tail_deriv K e a t).const_mul Q).const_add A

theorem weighted (hd : |d| = 1) (hK : 0 < K) (he : 0 < e) (hA : 0 ≤ A)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) :
    Envelope a b e K d (fun t => M*weight K e a A Q t) := by
  intro t _
  have hp := tail_pos K e a t
  have hk := decay_pos hK
  refine ⟨by unfold weight; positivity,_,((weight_deriv K e a A Q t).const_mul M).hasDerivWithinAt,?_⟩
  unfold weight
  field_simp
  have hh := (le_abs_self d).trans_eq hd
  linarith only [mul_nonneg hM hA,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ M*Q*tail K e a t by positivity)]

/-- A scalar at the right endpoint, with exponential decay of free entrance data.
In the reverse problem the complementary terminal value vanishes. -/
structure Channel (B : ℝ → Op n) (p : ℝ → ℝ) (q : ℝ → Vec n) (a b e K d : ℝ) : Prop where
  span : a ≤ b
  metric : Ready B a b e K
  dir : |d| = 1
  slow : ∀ x ∈ Icc a b, ∃ s, HasDerivWithinAt p s (Icc a b) x ∧
    |s| ≤ K*(e*|p x| + ‖q x‖)
  fast : Forced B a b e K d q (fun x => K*|p x|)

def Source (q : ℝ → Vec n) (a b d Q : ℝ) :=
  0 ≤ Q ∧ ((d = 1 ∧ ‖q a‖ ≤ Q) ∨ (d = -1 ∧ q b = 0))

namespace Channel
variable (h : Channel B p q a b e K d)
include h

theorem large : 1 ≤ K := h.metric.1.large
theorem pos : 0 < K := h.metric.1.pos
theorem small : 0 < e := h.metric.2.1

theorem fast_bound (hA : 0 ≤ A) (hs : Source q a b d Q)
    (hM : 0 ≤ M) (hp : ∀ t ∈ Icc a b, |p t| ≤ M * weight K e a A Q t)
    (ht : t ∈ Icc a b) :
    ‖q t‖ ≤ K*Q*tail K e a t + gain K*e*(K*M*weight K e a A Q t) := by
  have hk := h.pos
  have hf : Forced B a b e K d q (fun t => K*M*weight K e a A Q t) := by
    intro x hx
    obtain ⟨y,hy,hb⟩ := h.fast x hx
    refine ⟨y,hy,hb.trans (add_le_add le_rfl ?_)⟩
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp x hx) hk.le
  have hh {s} := h.metric.estimate (s := s) (t := t) h.dir hf (weighted h.dir hk h.small hA hs.1 (mul_nonneg hk.le hM))
  rcases hs.2 with ⟨hd,ha⟩|⟨hd,hb⟩
  · apply (hh (left_mem_Icc.mpr h.span) ht (by rw [hd,one_mul]; exact sub_nonneg.mpr ht.1)).trans
    apply add_le_add_left
    apply mul_le_mul (mul_le_mul_of_nonneg_left ha hk.le) _ (fade_pos _ _ _ _ _).le
      (mul_nonneg hk.le ((norm_nonneg _).trans ha))
    rw [fade,hd,one_mul,tail,Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ h.small.le
    linarith only [mul_nonneg (decay_pos hk).le (sub_nonneg.mpr ht.1)]
  · apply (hh (right_mem_Icc.mpr h.span) ht (by rw [hd,neg_one_mul,neg_nonneg,sub_nonpos]; exact ht.2)).trans
    rw [hb,norm_zero,mul_zero,zero_mul]
    exact add_le_add (mul_nonneg (mul_nonneg hk.le hs.1) (tail_pos _ _ _ _).le) le_rfl

end Channel
end Lyapunov
end ReturnLaws
