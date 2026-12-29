module

public import Statement
public import Proofs.ShotCompare

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform subexponential bounds in the enlarged height range -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
open Moving

theorem Transfer.propagate (h : P.Transfer n e C) (hs : s ∈ Icc P.u P.v)
    (ht : t ∈ Icc s P.v) :
    P.Z e t = P.propagator e t s (P.Z e s) := by
  have ht' : t ∈ Icc P.u P.v := ⟨hs.1.trans ht.1,ht.2⟩
  have hs' := Icc_subset_Icc hs.1 ht.2
  have hd (x) (hx : x ∈ Icc s t) : HasDerivWithinAt
      (fun y => P.inverseWeight e y • P.propagator e t y (P.Y e y)) 0 (Icc s t) x := by
    have hy := h.lin.2.2 x (hs' hx)
    have hy' : HasDerivAt (P.Y e) ((1/e) • (P.A e x (P.Y e x) + 0)) x := by simpa using hy
    simpa only [map_zero,smul_zero] using (h.retract ht' (hs' hx) hy').mono hs'
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun _ _ => (norm_zero (E := Vec d)).le) t (right_mem_Icc.mpr ht.1)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero,h.lin.initial ht',one_apply_eq_self] at hh
  unfold Z
  rw [map_smul]
  exact hh

theorem Regular.subexp (h : P.Regular n) (hc : P.Controlled) (hξ : 0 < ξ) :
    Small fun e => ∀ x ∈ Icc P.u P.v, ‖P.Z e x‖ ∈ Icc (Real.exp (-ξ/e)) (Real.exp (ξ/e)) := by
  obtain ⟨C,hC,ht⟩ := h.transfer
  have hu := (Tame.const C).mul hc.1.tame
  have hd : Tame fun e => (P.D e)⁻¹ := by
    apply Tame.log
    simp only [abs_inv,Real.log_inv,mul_neg]
    simpa using hc.2.2.neg
  have hl := (Tame.const (‖P.l P.v‖ * C)).mul hd
  have ha := left_mem_Icc.mpr h.uv.le
  filter_upwards [hu _ hξ,hl _ hξ,ht,hc.2.1] with e hu' hl' hh he
  intro x hx
  constructor
  · have hb := right_mem_Icc.mpr hx.2
    have h₁ : |P.D e| ≤ ‖P.l P.v‖ * C * ‖P.Z e x‖ := by
      rw [D,← Real.norm_eq_abs,hh.propagate hx hb,mul_assoc]
      apply ((P.l P.v).le_opNorm _).trans
      exact mul_le_mul_of_nonneg_left (((P.propagator e P.v x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hh.bd _ hx _ hb) (norm_nonneg _))) (norm_nonneg _)
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖P.l P.v‖ * C),abs_inv] at hl'
    apply le_trans _ (mul_le_mul_of_nonneg_right hl' (norm_nonneg _))
    rw [mul_right_comm,← div_eq_mul_inv,one_le_div (abs_pos.mpr he)]
    exact h₁
  rw [hh.propagate ha hx]
  exact ((P.propagator e x P.u).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (hh.bd _ ha _ hx) (norm_nonneg _)).trans
      ((le_abs_self _).trans hu'))

end Contact


namespace Allowance
variable {ω₀ : ℝ → ℝ} {e d a : ℝ}

theorem enlarge (h : Allowance ω₀) : Allowance (fun e => ω₀ e + 2*e*logScale e) := by
  constructor
  · filter_upwards [h.1,ScaleLimit.pos,logScale_tendsto.eventually (eventually_ge_atTop 0)]
      with e h₁ h₂ h₃
    positivity
  have hm := h.2.sub (ScaleLimit.log_small.const_mul 2)
  rw [mul_zero,sub_zero] at hm
  refine hm.congr (fun e => ?_)
  rw [logScale_eq]
  ring

theorem range (h : Allowance ω₀) (ha : 0 < a) :
    Small fun e => ∀ d, Wide ω₀ e d → |e * Real.log d| ≤ a := by
  filter_upwards [h.enlarge.2.eventually (gt_mem_nhds ha)] with e he
  exact fun d hd => hd.2.trans he.le

theorem sandwich (he : 0 < e) (hd : 0 < d) (hb : |e*Real.log d| ≤ a) :
    d ∈ Icc (Real.exp (-a/e)) (Real.exp (a/e)) := by
  constructor
  · rw [← Real.le_log_iff_exp_le hd,div_le_iff₀ he,mul_comm]
    exact (abs_le.mp hb).1
  rw [← Real.log_le_iff_le_exp hd,le_div_iff₀ he,mul_comm]
  exact (abs_le.mp hb).2

end Allowance

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ}

def scaledM (S : Shot s) (e d x : ℝ) := S.D.P.inverseWeight e x * S.M e d x

theorem scaledM_eq (S : Shot s) (e d x : ℝ) :
    S.scaledM e d x = (d / S.dLin e) * ‖S.D.P.Z e x‖ := by
  rw [scaledM,Contact.inverseWeight,M,Contact.Z,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_left_comm]

theorem M_scale (S : Shot s) (e d x : ℝ) :
    S.M e d x = Real.exp (S.D.P.S x/e) * S.scaledM e d x := by
  rw [scaledM,Contact.inverseWeight,← mul_assoc,← Real.exp_add,neg_div,
    add_neg_cancel,Real.exp_zero,one_mul]

theorem Stage.dlin (hs : S.Stage) : Small fun e => 0 < S.dLin e := by
  obtain ⟨_,_,hh⟩ := hs.regular.height hs.admissible.controlled hs.pos hs.length hs.coord 0
  exact hh.mono fun _ he => he.2.1

theorem Stage.ratio (hs : S.Stage) (hω₀ : Allowance ω₀) (hξ : 0 < ξ) :
    Small fun e => ∀ d, Wide ω₀ e d →
      d / S.dLin e ∈ Icc (Real.exp (-ξ/e)) (Real.exp (ξ/e)) := by
  filter_upwards [hs.dlin,ScaleLimit.pos,hω₀.range (half_pos hξ),
    hs.allowance.2.eventually (gt_mem_nhds (half_pos hξ))] with e hl he hr hb
  intro d hd
  apply Allowance.sandwich he (div_pos hd.1 hl)
  rw [Real.log_div hd.1.ne' hl.ne',mul_sub]
  exact (abs_sub _ _).trans (by linarith only [hr _ hd,hb])


theorem Stage.range (hs : S.Stage) (hω : Allowance ω₀) (hξ : 0 < ξ) :
    Small fun e => ∀ d, Wide ω₀ e d → ∀ x ∈ Icc S.D.P.u S.D.P.v,
      S.scaledM e d x ∈ Icc (Real.exp (-ξ/e)) (Real.exp (ξ/e)) := by
  filter_upwards [hs.ratio hω (half_pos hξ),
    hs.regular.subexp hs.admissible.controlled (half_pos hξ)] with e ha hb
  intro d hd x hx
  rw [scaledM_eq]
  obtain ⟨ha₁,ha₂⟩ := ha d hd
  obtain ⟨hb₁,hb₂⟩ := hb x hx
  constructor
  · apply le_trans _ (mul_le_mul ha₁ hb₁ (Real.exp_pos _).le ((Real.exp_pos _).le.trans ha₁))
    rw [← Real.exp_add,← add_div,← neg_add,add_halves]
  · apply (mul_le_mul ha₂ hb₂ (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← add_div,add_halves]

theorem scaledM_bound (he : 0 < e) (hs : S.D.P.S x ≤ -4*ξ)
    (hm : S.scaledM e d x ∈ Icc (Real.exp (-ξ/e)) (Real.exp (ξ/e))) :
    0 < S.M e d x ∧ S.M e d x ≤ Real.exp (-(3*ξ)/e) := by
  rw [M_scale]
  refine ⟨mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hm.1),?_⟩
  apply (mul_le_mul_of_nonneg_left hm.2 (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← add_div,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith only [hs]) he.le

theorem Stage.gap (hs : S.Stage) (hx : x ∈ Ico S.start S.D.P.b) :
    ∃ ξ > 0, ∀ y ∈ Icc S.start x, S.D.P.S y ≤ -4*ξ := by
  have h₀ := (hs.subset (left_mem_Icc.mpr (hs.ordered.trans hs.left_le))).1
  have h₁ (y) (hy : y ∈ Icc S.start x) : y ∈ Ico S.D.P.u S.D.P.b :=
    ⟨h₀.trans hy.1,hy.2.trans_lt hx.2⟩
  have hc : ContinuousOn S.D.P.S (Icc S.start x) := fun y hy =>
    (hs.regular.data ⟨(h₁ _ hy).1,(h₁ _ hy).2.le.trans hs.regular.span.2.le⟩).2.2.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1) hc
  refine ⟨-S.D.P.S y / 4,by linarith only [hs.regular.left _ (h₁ y hy)],?_⟩
  intro t ht
  exact (show S.D.P.S t ≤ S.D.P.S y from hm ht).trans_eq (by ring)

end Shot
end ReturnLaws
