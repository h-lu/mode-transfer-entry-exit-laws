module

public import Statement
public import Proofs.MotionContact
public import Proofs.MixedFixed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The size and sign needed at an extremum of the cosine -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

variable {S : Scale 0} {W z : ℝ}
open Passage.Plant

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p 1 H W tol)
include h

theorem fixed_peak (hw : (|(0:ℝ)|+1+W+2)*tol ≤ μ) :
    P.fixedAmp δ χ S.e ≠ 0 ∧ sgn (P.fixedAmp δ χ S.e) = sgn p ∧
      costReal S.e (P.fixedAmp δ χ S.e) ≤ (3+|H|)*S.α^2 := by
  obtain ⟨ha,hb,hc⟩ := h.correct (loss_one _) hw
  refine ⟨mt (P.fixed_zero ..).mp ha,?_,?_⟩
  · rw [fixed_sgn,hb,mul_one,retune,sgn_pos_factor (Real.exp_pos _)]
  have he := hc.trans (mul_le_of_le_one_right h.tiny.eps.le (by linarith only [h.relative]))
  rw [fixed_cost h.tiny.eps ha,h.rate.one_cut h.side.entry h.side.u_mem,add_sub_cancel_left]
  have hx := (abs_le.mp (h.phase one_ne_zero)).2
  simp only [abs_one,Real.log_one,mul_zero,zero_sub] at hx
  have ht := mul_le_mul_of_nonneg_right h.smallTol (sq_nonneg S.α)
  have hy := mul_le_mul_of_nonneg_left (neg_le_abs H) (sq_nonneg S.α)
  linarith only [(abs_le.mp he).2,hx,ht,hy,h.tiny.e_sq]

end Reading

theorem shift_sign {A D c r q : ℝ} (ha : A ≠ 0) (hc : c ≠ 0) (hp : 0 < q)
    (hs : sgn A = sgn (q*(c*r))) (hr : 0 < r*D) :
    0 < A*(c*D) := by
  have hh : 0 < q*(c*r)*(c*D) := by
    rw [show q*(c*r)*(c*D) = q*c^2*(r*D) by ring]
    exact mul_pos (by positivity) hr
  have hq := pos_of_mul_pos_left (show 0 < sgn (q*(c*r)) * (c*D) * |q*(c*r)| by
    rw [mul_right_comm,ReturnLaws.sgn_mul_abs]; exact hh) (abs_nonneg _)
  rw [← hs] at hq
  simpa only [mul_right_comm (sgn A) (c*D),ReturnLaws.sgn_mul_abs] using
    mul_pos hq (abs_pos.mpr ha)

end Graded
end ReturnLaws
