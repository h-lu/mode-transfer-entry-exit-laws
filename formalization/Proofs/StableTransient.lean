module

public import Statement
public import Proofs.ShotLaunch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A stable transient relative to a moving weight -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B A : ℝ → Op n} {f g : ℝ → Vec n} {W U : ℝ → ℝ}
    {a b s t x y r d e C K H L M : ℝ}

theorem Guard.fade_bound (h : Guard W a b e K) (he : 0 < e) (hx : x ∈ Icc a b) :
    W a * fade K e 1 a x ≤ tail K e a x * W x := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hh : W a * tail K e a x ≤ W x := by
    have hf := oriented_exp (g := fun t => -(W t)) (ξ := decay K)
      (abs_one : |(1:ℝ)| = 1) he (a := a) (b := b) ?_ ha hx (by simpa using hx.1)
    · rwa [neg_mul,neg_le_neg_iff,one_mul] at hf
    intro t ht
    obtain ⟨_,p,hp,h₁⟩ := h.slow _ ht
    exact ⟨_,hp.neg,by linarith only [h₁]⟩
  have hv : fade K e 1 a x = tail K e a x * tail K e a x := by
    rw [fade,tail,← Real.exp_add]
    congr 1
    ring
  rw [hv,← mul_assoc,mul_comm (tail K e a x) (W x)]
  exact mul_le_mul_of_nonneg_right hh (tail_pos _ _ _ _).le

theorem Ready.transient (h : Ready A a b e K) (hw : Guard W a b e K)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hi : ‖f a‖ ≤ H * W a)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hg : ∀ t ∈ Icc a b, ‖e • deriv f t - A t (f t)‖ ≤ L*W t)
    (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ (K*H*tail K e a x + gain K*L)*W x := by
  have he := h.2.1
  have hk := h.1.pos
  have hm : Forced A a b e K 1 f (fun t => L/e * W t) := by
    intro t ht
    refine ⟨(1/e) • (e • deriv f t - A t (f t)),?_,?_⟩
    · rw [← smul_add,add_sub_cancel,smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
      exact (hf _ ht).hasDerivAt.hasDerivWithinAt
    apply le_add_of_nonneg_of_le (mul_nonneg hk.le (norm_nonneg _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/e)]
    exact (mul_le_mul_of_nonneg_left (hg _ ht) (by positivity : 0 ≤ 1/e)).trans_eq (by ring)
  have hh := h.estimate abs_one hm (hw.envelope (div_nonneg hL he.le))
    (left_mem_Icc.mpr (hx.1.trans hx.2)) hx (by simpa using hx.1)
  rw [add_mul]
  apply hh.trans
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hk.le)
      (fade_pos _ _ _ _ _).le).trans
    rw [← mul_assoc,mul_assoc (K*H),mul_assoc (K*H)]
    exact mul_le_mul_of_nonneg_left (hw.fade_bound he hx) (by positivity)
  exact le_of_eq (by field_simp)


theorem tail_small (hk : 0 < K) (hab : a < b) (hr : 0 < r) :
    Small fun e => ∀ x ≥ b, tail K e a x ≤ r := by
  have hp := mul_pos (decay_pos hk) (sub_pos.mpr hab)
  filter_upwards [ScaleLimit.linear hp 1,ScaleLimit.id_zero.eventually (gt_mem_nhds hr),
    ScaleLimit.pos] with e hh he he'
  intro x hx
  rw [one_mul,← neg_mul] at hh
  exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (sub_le_sub_right hx a) (neg_nonpos.mpr (decay_pos hk).le))
    he'.le)).trans (hh.trans he.le)

end Lyapunov
end ReturnLaws
