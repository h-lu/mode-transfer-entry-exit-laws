module

public import Statement
public import Proofs.ShotPoint

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Forward bound from any starting section, with the leading exponential removed -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B A : ℝ → Op n} {f g : ℝ → Vec n} {W U : ℝ → ℝ}
    {a b s t x y r d e C K H L M : ℝ}
variable {p : ℝ → ℝ} {q : ℝ → Vec n} {Q : ℝ}

theorem Channel.restrict (h : Channel B p q a b e K d) (hs : s ∈ Icc a b) :
    Channel B p q s b e K d := by
  have ht := Icc_subset_Icc_left (b := b) hs.1
  refine ⟨hs.2,h.metric.sub ht,h.dir,?_,h.fast.sub ht⟩
  intro t hu
  obtain ⟨r,hr,hb⟩ := h.slow _ (ht hu)
  exact ⟨r,hr.mono ht,hb⟩

theorem Channel.forward (h : Channel B p q a b e K 1) (he : e ≤ 1)
    (hl : cost a b K * e ≤ 1/8)
    (hQ : 0 < Q) (hp : |p a| ≤ Q) (hq : ‖q a‖ ≤ Q) (hx : x ∈ Icc a b) :
    |p x| ≤ 18*Q ∧ ‖q x‖ ≤ (K+gain K*(K*18))*Q := by
  let A := |p b| + Q
  have ha : 0 < A := by unfold A; positivity
  have hs : Source q a b 1 Q := ⟨hQ.le,.inl ⟨rfl,hq⟩⟩
  have hm := h.majorize he (by linarith) ha (le_add_of_nonneg_right hQ.le) hs
  have h₁ := h.slow_bound he ha.le hs (by norm_num : (0:ℝ) ≤ 3) hm (left_mem_Icc.mpr h.span)
  rw [weight,tail,sub_self,mul_zero,zero_div,Real.exp_zero,mul_one] at h₁
  have h₂ : A+Q ≤ 6*Q := by
    have hh := abs_add_le (p b - p a) (p a)
    rw [sub_add_cancel,abs_sub_comm] at hh
    have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ A+Q by positivity)
    unfold A at *
    linarith only [ht,h₁,hh,hp]
  have ht : tail K e a x ≤ 1 := by
    rw [tail,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos h.pos).le)
        (sub_nonneg.mpr hx.1)) h.small.le
  have h₃ : weight K e a A Q x ≤ 6*Q :=
    (add_le_add le_rfl (mul_le_of_le_one_right hQ.le ht)).trans h₂
  have h₄ := (hm _ hx).trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  refine ⟨by linarith only [h₄],?_⟩
  have hk := h.pos
  have hg := gain_pos hk
  have hw := weight_pos ha hQ.le K e a x
  have hv := h.fast_bound ha.le hs (by norm_num : (0:ℝ) ≤ 3) hm hx
  linarith only [hv,mul_le_of_le_one_right (show 0 ≤ K*Q by positivity) ht,
    mul_le_mul_of_nonneg_right he (show 0 ≤ gain K * (K*3*weight K e a A Q x) by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ gain K * (K*3) by positivity)]

end Lyapunov


open Lyapunov

namespace Moving.Frame
variable {n : ℕ} {F : Frame n} {a b e K M : ℝ}

theorem Regular.forward_bound (h : F.Regular a b 1) :
    ∃ C > 0, Small fun e => ∀ y, F.Flow y a b 1 e →
      ∀ s ∈ Icc a b, ‖y s‖ = 1 → ∀ t ∈ Icc s b, ‖y t‖ ≤ C := by
  obtain ⟨K,hK,hc⟩ := h.channel
  obtain ⟨M,hm,hv⟩ := h.vector_bound
  obtain ⟨R,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn F.L (Icc a b) from fun _ hx => (h.l _ hx).continuousAt.continuousWithinAt)
  let Q := 1+|R| * M+|R|
  have hq : 0 < Q := by unfold Q; positivity
  have hk := hK.pos
  have hg := gain_pos hk
  refine ⟨18*Q*M + (K+gain K*(K*18))*Q,by positivity,?_⟩
  filter_upwards [hc,ScaleLimit.mul_small (Lyapunov.cost a b K)
    (by norm_num : (0:ℝ) < 1/8)] with e hc' he
  intro y hy s hs hs' t ht
  have h₀ := (hc'.2.2 y hy).restrict hs
  have hl : Lyapunov.cost s b K * e ≤ 1/8 := by
    apply le_trans _ he.le
    apply mul_le_mul_of_nonneg_right _ h₀.small.le
    exact mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub_left hs.1 b) le_rfl)
      (slope_pos hk).le
  have hr' := (hr s hs).trans (le_abs_self _)
  have hp : |F.amp y s| ≤ Q := by
    rw [amp,← Real.norm_eq_abs]
    apply ((F.L s).le_opNorm _).trans
    rw [hs',mul_one]
    exact hr'.trans (le_add_of_nonneg_left (by positivity))
  have hq' : ‖F.perp y s‖ ≤ Q := by
    apply (F.perp_bound _ _).trans
    rw [hs',mul_one]
    exact (add_le_add le_rfl (mul_le_mul hr' (hv _ hs) (norm_nonneg _) (abs_nonneg _))).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨h₁,h₂⟩ := h₀.forward hc'.1 hl hq hp hq' ht
  exact (norm_est _ (hv t ⟨hs.1.trans ht.1,ht.2⟩)).trans
    (add_le_add (mul_le_mul_of_nonneg_right h₁ hm.le) h₂)
end Moving.Frame


set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

def propagator (P : Contact d) (e t s : ℝ) := normEvol (P.A e) P.lam e t s

theorem Linear.initial (h : P.Linear e) (hs : s ∈ Icc P.u P.v) : P.propagator e s s = 1 := by
  simp [propagator,normEvol,h.1.self hs]

namespace Regular
variable (h : P.Regular n)
include h

theorem column : Small fun e => ∀ s ∈ Icc P.u P.v, ∀ v : Vec d,
    P.frame.Flow (fun x => P.propagator e x s v) P.u P.v 1 e := by
  filter_upwards [ScaleLimit.pos,h.generator,h.linear] with e he hg hl
  intro s hs v x hx
  have hd := (normEvol_forward hl.1 h.lam_cont hx hs).clm_apply
    (hasDerivWithinAt_const x (Icc P.u P.v) v)
  apply hd.congr_deriv
  rw [map_zero,add_zero,smul_apply,← hg x hx,mul_apply_eq_comp]
  simp only [add_apply,smul_apply,outer,ContinuousLinearMap.smulRight_apply]
  rw [smul_add,← mul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
  simp only [propagator,Moving.Frame.perp,Moving.Frame.amp,map_sub,map_smul,h.right_block hx,
    smul_neg,sub_neg_eq_add]

theorem propagator_bound : ∃ C > 0, Small fun e =>
    ∀ s ∈ Icc P.u P.v, ∀ t ∈ Icc s P.v, ‖P.propagator e t s‖ ≤ C := by
  obtain ⟨C,hC,hv⟩ := h.forward.forward_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,h.column,h.linear] with e hb hc hl
  intro s hs t ht
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC.le
  intro v hv'
  exact hb _ (hc s hs v) s hs (by rw [hl.initial hs,one_apply_eq_self,hv']) t ht

end Regular
end Contact
end ReturnLaws
