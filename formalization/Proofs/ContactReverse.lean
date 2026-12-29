module

public import Statement
public import Proofs.ContactFlow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The actual reverse test as a dual-frame solution -/

set_option synthInstance.maxHeartbeats 160000

theorem normEvol_reverse {d : ℕ} {a b x y e : ℝ} {A : ℝ → Op d} {g : ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    HasDerivWithinAt (fun t => normEvol A g e y t)
      ((-1/e) • (normEvol A g e y x * (A x - g x • 1))) (Icc a b) x := by
  apply ((discount_reverse hg e hx hy).fun_smul (evol_reverse hA e hx hy)).congr_deriv
  change _ = (-1/e) • ((discount g e y x • evol A e y x) * (A x - g x • 1))
  rw [op_smul_mul,mul_sub,op_mul_smul,mul_one,smul_sub]
  simp only [smul_neg,smul_smul,smul_sub]
  match_scalars <;> ring

namespace Moving

theorem adj_outer {n : ℕ} (v : Vec n) (l : Row n) (w : Vec n) :
    adj n (outer v l) w = pair n v w • (pair n).symm l := by
  apply (pair n).injective
  ext z
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,smul_apply,pair_apply,adj_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    outer,ContinuousLinearMap.smulRight_apply,real_inner_smul_right,pair_apply,real_inner_comm]
  exact mul_comm _ _

end Moving

open Moving
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
namespace Regular
variable (h : P.Regular n)
include h

theorem back_deriv (hA : ContinuousOn (P.A e) (Icc P.u P.v)) (hx : x ∈ Icc P.u P.v) :
    HasDerivWithinAt (P.back e)
      ((-1/e) • (P.back e x).comp (P.A e x - P.lam x • 1)) (Icc P.u P.v) x := by
  have ht := normEvol_reverse (e := e) hA h.lam_cont hx (right_mem_Icc.mpr h.uv.le)
  apply ((hasDerivWithinAt_const x (Icc P.u P.v) (P.l P.v)).clm_comp ht).congr_deriv
  rw [ContinuousLinearMap.zero_comp,zero_add,ContinuousLinearMap.comp_smul]
  rfl

theorem reverse_deriv (hA : ContinuousOn (P.A e) (Icc P.u P.v)) (hx : x ∈ Icc P.u P.v) :
    HasDerivWithinAt (P.reverseCol e)
      ((-1/e) • adj d (P.A e x - P.lam x • 1) (P.reverseCol e x)) (Icc P.u P.v) x := by
  apply ((Moving.pair d).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x
    (h.back_deriv hA hx)).congr_deriv
  change (Moving.pair d).symm (_ • _) = _
  rw [map_smul,pair_adj]
  rfl


theorem reverse_flow : Small fun e => P.frame.dual.Flow (P.reverseCol e) P.u P.v (-1) e := by
  filter_upwards [ScaleLimit.pos,h.coeff_cont,h.generator] with e he hc hg
  intro x hx
  apply (h.reverse_deriv hc hx).congr_deriv
  rw [← hg _ hx,map_add,map_add,map_smul,add_apply,add_apply,smul_apply,adj_outer,
    smul_add,← mul_smul,neg_div,neg_mul,one_div,inv_mul_cancel₀ he.ne',neg_one_smul]
  rw [Moving.Frame.perp,map_sub,map_smul,h.forward.dual_right hx,smul_neg,sub_neg_eq_add]
  rfl

theorem reverse_end : Small fun e => P.reverseCol e P.v = P.frame.dual.V P.v := by
  filter_upwards [h.linear] with e he
  have ht := he.1.self (right_mem_Icc.mpr h.uv.le)
  simp [reverseCol,back,normEvol,ht,Moving.Frame.dual]
  rfl

theorem back_close (hx : x ∈ Ioo P.u P.v) (j : ℕ) :
    JetClose j P.back P.frame.L x := by
  have hv := h.reverse
  have ha : Small fun e => P.frame.dual.amp (P.reverseCol e) P.v = 1 := by
    filter_upwards [h.reverse_end] with e he
    rw [Moving.Frame.amp,he,hv.test _ (right_mem_Icc.mpr h.uv.le)]
  have hs : Small fun e =>
      Lyapunov.Source (P.frame.dual.perp (P.reverseCol e)) P.u P.v (-1) 0 := by
    filter_upwards [h.reverse_end,ha] with e he he'
    exact ⟨le_rfl,.inr ⟨rfl,by rw [Moving.Frame.perp,he',one_smul,he,sub_self]⟩⟩
  have hh := hv.close h.reverse_flow ha hs (Tame.const 0) hx j
  have hc := hh.map (H := Moving.pair d) (Moving.pair d).contDiff.contDiffAt
  simpa only [reverseCol,Moving.Frame.dual,ContinuousLinearEquiv.apply_symm_apply] using! hc

end Regular
end Contact
end ReturnLaws
