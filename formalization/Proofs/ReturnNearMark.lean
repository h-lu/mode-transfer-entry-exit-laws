module

public import Statement
public import Proofs.ReturnMatchCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform interior location for small signed amplitude costs -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

variable {tol : ℝ}

structure Bracket (P : Passage n d m) (γ δ e M η tol : ℝ) : Prop where
  side : P.Admissible γ
  rate : P.Rate e η
  ramp : P.Ramp δ e M
  small : M*e ≤ η
  start : 4*η ≤ γ
  finish : M*(5*η) ≤ P.v-P.b
  radius : M*(5*η) < tol

namespace Bracket
variable (h : P.Bracket γ δ e M η tol)
include h

theorem eps : e ≤ η := (le_mul_of_one_le_left h.ramp.step.le h.ramp.large).trans h.small

theorem base : |P.pivot δ e P.b| ≤ 2*η := by
  have hc := h.rate.action_close (h.side.entry.finish h.side.b_mem).1
  rw [h.side.vanish,sub_zero] at hc
  have hu := (h.ramp.change _ h.side.b_mem).trans h.small
  have hh := abs_sub_le (P.pivot δ e P.b) (P.action e P.b) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans ((add_le_add hu hc).trans_eq (by ring))

theorem root (hz : |z| ≤ 3*η) :
    ∃ p, P.Mark δ e z p ∧ |p-P.b| < tol := by
  have hb := h.side.budget h.side.u_mem
  rw [intervalIntegral.integral_same,add_zero] at hb
  have hu := (abs_le.mp (h.rate.action_close (h.side.entry.finish h.side.u_mem).1)).2
  have h₀ : P.pivot δ e P.u ≤ z := by
    rw [pivot_start]
    linarith only [hb,hu,(abs_le.mp hz).1,h.start]
  have h₁ : z ≤ P.pivot δ e P.v := by
    apply le_of_mul_le_mul_left _ h.ramp.pos
    have hd := h.ramp.secant h.side.b_mem h.side.v_mem h.side.bv.le
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp h.base).1 h.ramp.pos.le
    have hj := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 h.ramp.pos.le
    linarith only [hi,hj,hd,h.finish]
  obtain ⟨p,hp⟩ := h.ramp.mark h.side.uv.le h₀ h₁
  refine ⟨p,hp,(h.ramp.inverse h.side.b_mem hp.1).trans_lt (lt_of_le_of_lt ?_ h.radius)⟩
  rw [hp.2]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    ((add_le_add hz h.base).trans_eq (by ring))) h.ramp.pos.le

end Bracket

end Passage
end ReturnLaws
