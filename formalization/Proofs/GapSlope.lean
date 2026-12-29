module

public import Statement
public import Proofs.GapEquation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform slow and fast differential inequalities -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Arc
variable {J : P.Arc a b} {N : ℝ} {v : Vec n} {f : ℝ → Vec n}
open Expansion



def driftSize (M : ℝ) := M + 2*M^2
def rowSize (M : ℝ) := M + M*driftSize M
def scale (M : ℝ) := (M^2 + rowSize M) + (driftSize M + M + rowSize M)

theorem scale_pos (hm : 0 < M) : 0 < scale M := by
  unfold scale rowSize driftSize; positivity

namespace Bounds
variable (h : J.Bounds M) (H : P.Expansion X δ e M)
include h H

theorem transport (ht : t ∈ Icc a b) : |J.c δ t| ≤ 2*M^2 := by
  obtain ⟨hm,hv,_⟩ := h.data ht
  have hx := (H.first t (J.domain ht)).1
  have hy := (P.A₁ δ t).le_of_opNorm_le hx (J.V t)
  rw [(J.unit ht).2,mul_one] at hy
  rw [c,← Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  have hh (y : Vec n) (h : ‖y‖ ≤ M) : ‖J.L t y‖ ≤ M*M :=
    ((J.L t).le_of_opNorm_le hm y).trans (mul_le_mul_of_nonneg_left h H.pos.le)
  exact (add_le_add (hh _ hy) (hh _ hv)).trans_eq (by ring)

theorem drift (ht : t ∈ Icc a b) (y : Vec n) :
    ‖J.delta X δ e t y‖ ≤ driftSize M * ‖y‖ := by
  rw [delta,sub_apply,smul_apply,one_apply_eq_self,driftSize,add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add ((normalized P X δ e t).le_of_opNorm_le (H.bound (J.domain ht)) y)
    (mul_le_mul_of_nonneg_right (h.transport H ht) (norm_nonneg _))

theorem row (ht : t ∈ Icc a b) (y : Vec n) :
    ‖J.coeffRow X δ e t y‖ ≤ rowSize M * ‖y‖ := by
  obtain ⟨hl,_,hw⟩ := h.data ht
  rw [rowSize,add_mul,mul_assoc,coeffRow,add_apply,ContinuousLinearMap.comp_apply]
  exact (norm_add_le _ _).trans (add_le_add ((deriv J.L t).le_of_opNorm_le hw _)
    (((J.L t).le_of_opNorm_le hl _).trans (mul_le_mul_of_nonneg_left (h.drift H ht y) H.pos.le)))

theorem axial (ht : t ∈ Icc a b) :
    ‖J.coeffRow X δ e t (J.V t)‖ ≤ M^2*e := by
  rw [J.balance ht]
  have hb := (normalized P X δ e t - P.A₁ δ t).le_of_opNorm_le (H.error (J.domain ht)) (J.V t)
  rw [(J.unit ht).2,mul_one] at hb
  exact ((J.L t).le_of_opNorm_le (h.data ht).1 _).trans
    ((mul_le_mul_of_nonneg_left hb H.pos.le).trans_eq (by ring))

theorem slow (ht : t ∈ Icc a b) (y : Vec n) :
    |J.coeffRow X δ e t y| ≤ scale M * (e*|J.L t y| + ‖J.Q t y‖) := by
  have hm := H.pos
  have he := H.small.1
  have h₁ : M^2 ≤ scale M := by unfold scale rowSize driftSize; nlinarith [pow_pos hm 3]
  have h₂ : rowSize M ≤ scale M := by unfold scale rowSize driftSize; nlinarith [pow_pos hm 3]
  have hy : y = J.L t y • J.V t + J.Q t y := (add_sub_cancel _ _).symm
  rw [← Real.norm_eq_abs,mul_add]
  conv_lhs => arg 1; arg 2; rw [hy]
  rw [map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  refine add_le_add ?_ ((h.row H ht _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left ((h.axial H ht).trans
    (mul_le_mul_of_nonneg_right h₁ he.le)) (abs_nonneg _)).trans_eq (by ring)

theorem fast (ht : t ∈ Icc a b) (y : Vec n) :
    ‖J.delta X δ e t y - J.L t y • deriv J.V t - J.coeffRow X δ e t y • J.V t‖ ≤
      scale M * ‖J.Q t y‖ + scale M * |J.L t y| := by
  have hm := H.pos
  have hy : ‖y‖ ≤ ‖J.Q t y‖ + |J.L t y| := by
    have h := norm_le_norm_sub_add y (J.L t y • J.V t)
    simpa only [Q,norm_smul,(J.unit ht).2,mul_one,Real.norm_eq_abs] using h
  have h₁ : driftSize M + M + rowSize M ≤ scale M := by
    unfold scale rowSize driftSize; nlinarith [pow_pos hm 3]
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ ‖J.Q t y‖ + |J.L t y| by positivity)
  rw [← mul_add]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,(J.unit ht).2,mul_one]
  apply (add_le_add (norm_sub_le _ _) (h.row H ht _)).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply le_trans _ h₂
  rw [add_mul,add_mul]
  have hd : 0 ≤ driftSize M := by unfold driftSize; positivity
  have hr : 0 ≤ rowSize M := by unfold rowSize; positivity
  exact add_le_add (add_le_add
    ((h.drift H ht _).trans (mul_le_mul_of_nonneg_left hy hd))
    (by
      rw [mul_comm]
      exact mul_le_mul (h.data ht).2.1 (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _) hm.le))
    (mul_le_mul_of_nonneg_left hy hr)

theorem channel (hM : M ≤ N) (hN : scale M ≤ N) (he : e*(N+2*N*N) ≤ 1/4)
    (hf : J.Runs X δ e f) :
    Channel J.B (fun t => J.L t (f t)) (fun t => J.Q t (f t)) a b e N 1 := by
  refine ⟨J.span.le,⟨h.1.mono hM,H.small.1,he⟩,abs_one,fun t ht =>
    ⟨_,hf.amplitude ht,?_⟩,fun t ht => ⟨_,hf.complement ht,?_⟩⟩
  · have he' := H.small.1
    exact (h.slow H ht (f t)).trans (mul_le_mul_of_nonneg_right hN (by positivity))
  exact (h.fast H ht (f t)).trans (add_le_add
    (mul_le_mul_of_nonneg_right hN (norm_nonneg _)) (mul_le_mul_of_nonneg_right hN (abs_nonneg _)))

end Bounds

end Arc
end Passage
end ReturnLaws
