module

public import Statement
public import Proofs.StableForward

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform tracking for a channel with small initial complement -/

namespace Lyapunov
variable {n : ℕ} {B : ℝ → Op n} {p : ℝ → ℝ} {q : ℝ → Vec n}
    {a b s t x e C K A Q L M : ℝ}

namespace Channel

def drag (a b K Q : ℝ) := cost a b K * (1+18*Q) * (1+Q)

def drift (a b K Q : ℝ) := 2*drag a b K Q + K*Q + gain K * (K*(18*Q)*(1+Q))

theorem drift_pos (hab : a ≤ b) (hk : 0 < K) (hQ : 0 < Q) : 0 < drift a b K Q := by
  have := cost_pos hab hk
  have := gain_pos hk
  unfold drift drag
  positivity

theorem track (h : Channel B p q a b e K 1) (he : e ≤ 1)
    (hl : cost a b K * e ≤ 1/8) (hQ : 0 < Q)
    (hp : |p a| ≤ Q) (hq : ‖q a‖ ≤ Q*e) (hx : x ∈ Icc a b) :
    |p x - p a| + ‖q x‖ ≤ drift a b K Q * e := by
  have hk := h.pos
  have hs := h.small
  have hc := cost_pos h.span hk
  have hg := gain_pos hk
  have hm := mul_le_of_le_one_right hQ.le he
  have hsrc : Source q a b 1 (Q*e) := ⟨(mul_pos hQ hs).le,.inl ⟨rfl,hq⟩⟩
  have hμ : 0 ≤ 18*Q := by positivity
  have hu (t) (ht : t ∈ Icc a b) : |p t| ≤ 18*Q * weight K e a 1 (Q*e) t :=
    (h.forward he hl hQ hp (hq.trans hm) ht).1.trans (le_mul_of_one_le_right hμ
      (le_add_of_nonneg_right (mul_nonneg (mul_pos hQ hs).le (tail_pos ..).le)))
  have ht (t) (ht : t ∈ Icc a b) : tail K e a t ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos hk).le)
        (sub_nonneg.mpr ht.1)) hs.le)
  have hw (t) (hh : t ∈ Icc a b) : weight K e a 1 (Q*e) t ≤ 1+Q :=
    add_le_add le_rfl ((mul_le_of_le_one_right (mul_pos hQ hs).le (ht _ hh)).trans hm)
  have hd (t) (hh : t ∈ Icc a b) : |p t-p b| ≤ drag a b K Q*e := by
    apply (h.slow_bound he zero_le_one hsrc hμ hu hh).trans
    exact (mul_le_mul_of_nonneg_left (hw _ hh) (by positivity :
      0 ≤ cost a b K*(1+18*Q)*e)).trans_eq (by unfold drag; ring)
  have hv := h.fast_bound zero_le_one hsrc hμ hu hx
  have hz := hd a (left_mem_Icc.mpr h.span)
  rw [abs_sub_comm] at hz
  unfold drift
  linarith only [hv, hz,hd _ hx,abs_sub_le (p x) (p b) (p a),
    mul_le_of_le_one_right (by positivity : 0 ≤ K*(Q*e)) (ht _ hx),
    mul_le_mul_of_nonneg_left (hw _ hx) (by positivity : 0 ≤ gain K*e*(K*(18*Q)))]

end Channel
end Lyapunov
end ReturnLaws
