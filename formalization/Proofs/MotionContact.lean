module

public import Statement
public import Proofs.PhysicalPosition

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One first hit with a refined logarithmic location estimate -/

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

def delayCost (M W K L δ : ℝ) :=
  let J := travel M 0 W
  M * ((M*J+M)*J + M + 1 + K + L) + Passage.Plant.reach M δ

theorem delayCost_pos (hm : 0 < M) (hw : 0 ≤ W) (hk : 0 < K) (hl : 0 < L) (δ : ℝ) :
    0 < delayCost M W K L δ := by
  have := reach_pos hm δ
  unfold delayCost travel
  dsimp only
  positivity

theorem loss_one (η : ℝ) : loss η 1 ≤ ↑(0:ℝ) := by
  simp only [loss,ite_eq_right one_ne_zero,abs_one,Real.log_one,mul_zero,le_refl]

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p 1 H W tol)
include h

theorem finer (hw : (|(0:ℝ)|+1+W+2)*tol ≤ μ)
    (ha : P.Mark δ S.e (costReal S.e (P.amp δ S.e χ)) a)
    (hd : |a-P.b| ≤ travel M 0 W * S.α^2)
    (hx : |x-a| ≤ Passage.Plant.reach M δ*S.e)
    (he : (S.α^2)^2 = S.e)
    (hp : |costReal S.e p - z| ≤ K*S.e)
    (hf : |P.cutShift f| ≤ L*S.e) :
    |x-P.b-z/P.lam P.b| ≤ delayCost M W K L δ*S.e := by
  have hm := h.ramp.pos
  have hb := h.side.b_mem
  have hi := h.tiny.eps
  have hW := (abs_nonneg _).trans h.bound
  let J := travel M 0 W
  have hj : 0 < J := by unfold J travel; positivity
  have ht : |P.pivot δ S.e a - P.pivot δ S.e P.b - P.lam P.b * (a-P.b)| ≤
      (M*J+M)*J*S.e := by
    apply (h.ramp.taylor h.slope hb ha.1).trans
    apply (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hd hm.le)
      (mul_le_mul_of_nonneg_right h.tiny.e_sq hm.le)) hd (abs_nonneg _) (by positivity)).trans_eq
    rw [← he]
    dsimp only [J]
    ring
  have hc := (h.correct (loss_one _) hw).2.2
  have hu := hc.trans (mul_le_of_le_one_right hi.le (by linarith only [h.relative]))
  rw [mul_one,retune_cost hi h.nonzero] at hu
  rw [ha.2] at ht
  have hl := h.side.lam_pos hb
  have hg : |P.lam P.b * (a-P.b-z/P.lam P.b)| ≤
      ((M*J+M)*J + M + 1 + K + L) * S.e := by
    rw [mul_sub,mul_div_cancel₀ _ hl.ne']
    have hh := h.at_base
    rw [abs_le] at ht hu hp hf hh ⊢
    constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,hp.1,hp.2,hf.1,hf.2,hh.1,hh.2]
  rw [abs_mul,abs_of_pos hl] at hg
  have hv := mul_le_mul_of_nonneg_left hg hm.le
  rw [← mul_assoc] at hv
  have hh := (le_mul_of_one_le_left (abs_nonneg _) (h.ramp.base _ hb).1).trans hv
  change _ ≤ (M * ((M*J+M)*J + M + 1 + K + L) + Passage.Plant.reach M δ) * S.e
  rw [abs_le] at hh hx ⊢
  constructor <;> linarith only [hh.1,hh.2,hx.1,hx.2]

end Reading

end Graded
end ReturnLaws
