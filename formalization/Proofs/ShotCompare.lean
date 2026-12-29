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


/-! ## Weighted variation of constants for the physical trajectories -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {f g : ℝ → Vec d} {v : Vec d}

def inverseWeight (P : Contact d) (e x : ℝ) := Real.exp (-P.S x/e)

theorem inverse_pos (P : Contact d) (e x : ℝ) : 0 < P.inverseWeight e x := Real.exp_pos _

structure Transfer (P : Contact d) (n : ℕ) (e C : ℝ) : Prop where
  reg : P.Regular n
  pos : 0 < e
  large : 0 < C
  lin : P.Linear e
  cont : ContinuousOn (P.A e) (Icc P.u P.v)
  bd : ∀ s ∈ Icc P.u P.v, ∀ t ∈ Icc s P.v, ‖P.propagator e t s‖ ≤ C

theorem Regular.transfer (h : P.Regular n) : ∃ C > 0, Small fun e => P.Transfer n e C := by
  obtain ⟨C,hC,hb⟩ := h.propagator_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [ScaleLimit.pos,h.linear,h.coeff_cont,hb] with e he hl ha hh
  exact ⟨h,he,hC,hl,ha,hh⟩

namespace Transfer
variable (h : P.Transfer n e C)
include h

theorem retract (ht : t ∈ Icc P.u P.v) (hx : x ∈ Icc P.u P.v)
    (hf : HasDerivAt f ((1/e) • (P.A e x (f x) + v)) x) :
    HasDerivWithinAt (fun s => P.inverseWeight e s • P.propagator e t s (f s))
      ((P.inverseWeight e x/e) • P.propagator e t x v) (Icc P.u P.v) x := by
  have hd := normEvol_reverse (e := e) h.cont h.reg.lam_cont hx ht
  have hs := (((h.reg.data hx).2.2.neg.div_const e).exp)
  apply (hs.hasDerivWithinAt.fun_smul (hd.clm_apply hf.hasDerivWithinAt)).congr_deriv
  simp only [inverseWeight,propagator,Pi.neg_apply,smul_apply,mul_apply_eq_comp,sub_apply,
    one_apply_eq_self,map_smul,map_sub,map_add,smul_add,smul_sub,smul_smul]
  module

theorem estimate (ha : a ∈ Icc P.u P.v) (ht : t ∈ Icc a P.v)
    (hf : ∀ x ∈ Icc a t, HasDerivAt f ((1/e) • (P.A e x (f x) + g x)) x)
    (hg : ∀ x ∈ Icc a t, P.inverseWeight e x * ‖g x‖ ≤ M) (h₀ : f a = 0) :
    P.inverseWeight e t * ‖f t‖ ≤ C*M/e*(t-a) := by
  have hu : t ∈ Icc P.u P.v := ⟨ha.1.trans ht.1,ht.2⟩
  have hs := Icc_subset_Icc ha.1 ht.2
  have hd (x) (hx : x ∈ Icc a t) := (h.retract hu (hs hx) (hf x hx)).mono hs
  have hb (x) (hx : x ∈ Ico a t) :
      ‖(P.inverseWeight e x/e) • P.propagator e t x (g x)‖ ≤ C*M/e := by
    have hi := Ico_subset_Icc_self hx
    have hp := P.inverse_pos e x
    have he := h.pos
    have h₁ := ((P.propagator e t x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.bd _ (hs hi) _ ⟨hi.2,ht.2⟩) (norm_nonneg (g x)))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp he),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ he.le
    exact (mul_le_mul_of_nonneg_left h₁ hp.le).trans ((mul_left_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (hg _ hi) h.large.le))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t (right_mem_Icc.mpr ht.1)
  rwa [h₀,map_zero,smul_zero,sub_zero,h.lin.initial hu,one_apply_eq_self,norm_smul,
    Real.norm_eq_abs,abs_of_pos (P.inverse_pos e t)] at hh

end Transfer
end Contact


set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback

def reference (S : Shot s) (e d x : ℝ) := (d/S.dLin e) • S.D.P.Y e x

def err (S : Shot s) (e d x : ℝ) := S.y e d x - S.reference e d x

def err₁ (S : Shot s) (e d x : ℝ) := S.variation e d x - S.reference e d x

def error (S : Shot s) (e d x : ℝ) :=
  S.D.P.inverseWeight e x * (‖S.err e d x‖ + ‖S.err₁ e d x‖)

theorem reference_norm (hl : 0 < S.dLin e) (hd : 0 < d) (x : ℝ) :
    ‖S.reference e d x‖ = S.M e d x := by
  rw [reference,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hd hl),M]

theorem reference_deriv (hl : S.D.P.Linear e) (hx : x ∈ Icc S.D.P.u S.D.P.v) (d : ℝ) :
    HasDerivAt (S.reference e d) ((1/e) • S.D.P.A e x (S.reference e d x)) x := by
  apply ((hl.2.2 x hx).const_smul (d/S.dLin e)).congr_deriv
  rw [reference,map_smul,smul_comm]

theorem Model.Valid.error_zero {F : S.Model e} (h : F.Valid d x)
    (hl : S.D.P.Linear e) (hb : S.D.P.Line e S.left) :
    S.err e d S.start = 0 ∧ S.err₁ e d S.start = 0 := by
  obtain ⟨hy,hv⟩ := h.initial
  rw [err,err₁,hy,hv,data_eq hb hl,reference,sub_self]
  exact ⟨rfl,rfl⟩

namespace Model.Valid
variable {F : S.Model e} (h : F.Valid d x)
include h

theorem col_deriv (hl : S.D.P.Linear e) (hx : x ∈ Icc S.D.P.u S.D.P.v) :
    HasDerivAt (S.err e d)
      ((1/e) • (S.D.P.A e x (S.err e d x) + S.source e d x)) x := by
  apply (h.deriv.sub (reference_deriv hl hx d)).congr_deriv
  simp only [rhs,Feedback.field,err,source,nonlin,map_sub,smul_add,smul_sub]
  abel

theorem var_deriv (hl : S.D.P.Linear e) (hx : x ∈ Icc S.D.P.u S.D.P.v)
    (hf : DifferentiableAt ℝ (S.D.nonlin x e) (S.y e d x)) :
    HasDerivAt (S.err₁ e d)
      ((1/e) • (S.D.P.A e x (S.err₁ e d x) + S.tangentSource e d x)) x := by
  apply (h.linear.sub (reference_deriv hl hx d)).congr_deriv
  simp only [rhs_deriv hf,smul_apply,add_apply,err₁,tangentSource,map_sub,smul_add,smul_sub]
  abel

end Model.Valid


theorem Model.Valid.error_estimate {F : S.Model e} (hv : F.Valid d t)
    (hs : S.Stage) (ht : t ∈ Icc S.start S.right) (h : S.D.P.Transfer S.D.n e C)
    (hb : S.D.P.Line e S.left)
    (hd : ∀ x ∈ Icc S.start t, DifferentiableAt ℝ (S.D.nonlin x e) (S.y e d x))
    (hg : ∀ x ∈ Icc S.start t,
      S.D.P.inverseWeight e x * ‖S.source e d x‖ ≤ M ∧
      S.D.P.inverseWeight e x * ‖S.tangentSource e d x‖ ≤ M) :
    S.error e d t ≤ 2*(C*M/e*(t-S.start)) := by
  have hi := hv.error_zero h.lin hb
  have hr := hs.subset (left_mem_Icc.mpr (ht.1.trans ht.2))
  have ht' : t ∈ Icc S.start S.D.P.v := ⟨ht.1,(hs.subset ht).2⟩
  have hw (x) (hx : x ∈ Icc S.start t) := hv.mono (Icc_subset_uIcc hx)
  have hm := (Icc_subset_Icc_right ht.2).trans hs.subset
  rw [error,mul_add,two_mul]
  exact add_le_add
    (h.estimate hr ht' (fun _ hx => (hw _ hx).col_deriv h.lin (hm hx))
      (fun _ hx => (hg _ hx).1) hi.1)
    (h.estimate hr ht' (fun _ hx => (hw _ hx).var_deriv h.lin (hm hx) (hd _ hx))
      (fun _ hx => (hg _ hx).2) hi.2)

theorem Model.Valid.cont_error {F : S.Model e} (hv : F.Valid d t)
    (hs : S.Stage) (ht : t ∈ Icc S.start S.right) (hl : S.D.P.Linear e) :
    ContinuousOn (S.error e d) (Icc S.start t) := by
  intro x hx
  have hx' := hs.subset (Icc_subset_Icc_right ht.2 hx)
  have hm := hv.mono (Icc_subset_uIcc hx)
  have hr := (reference_deriv hl hx' d).continuousAt
  have hi := (((hs.regular.data hx').2.2.neg.div_const e).exp).continuousAt
  exact (hi.mul (((hm.deriv.continuousAt.sub hr).norm).add
    ((hm.linear.continuousAt.sub hr).norm))).continuousWithinAt

end Shot
end ReturnLaws
