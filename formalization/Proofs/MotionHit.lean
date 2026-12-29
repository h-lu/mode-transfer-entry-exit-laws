module

public import Statement
public import Proofs.MotionShift
public import Proofs.MotionSigns
public import Proofs.MotionContact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The leading displacement and the fourth-order delay at the very same contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

def MotionAt (G : Graded n k 0) (m : ℕ) (P : Passage n d 1) (δ : ℝ)
    (j : ℕ) (C tol e : ℝ) :=
  let S := chainScale k m e
  let L := P.lam P.b
  ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ e x Y ∧ Outward Y.y x ∧
    |x - P.b + G.realGain m / L * S.α^2| ≤ tol*S.α^2 ∧
    (0 < G.corner m → x < P.b) ∧
    (G.corner m < 0 → k = 3 → P.b < x) ∧
    (G.corner m < 0 → 5 ≤ k → x < P.b) ∧
    (G.corner m < 0 → k = 4 → j = 0 → G.Pure m (P.left onlyCut) (P.right onlyCut) →
      |x - P.b - 3*e*logScale e/(4*L)| ≤ C*e)

theorem Chain.motion_hit (hc : G.Chain m u₀ v₀)
    (h : Reading P (chainScale k m e) (G.modeRate m e) γ δ χ M μ C τ
        (chainPrice k m j₀ e D) 1 (G.realGain m) |G.realGain m| ε)
    (hd : Window.Factor D K)
    (hf : G.corner m < 0 → k = 4 → G.Pure m u₀ v₀ → |P.cutShift (G.modeRate m e)| ≤ L*e)
    (hw : (|(0:ℝ)|+1+|G.realGain m|+2)*ε ≤ μ)
    (hl : locationCost M 0 |G.realGain m| δ*ε ≤ η)
    (ht : η ≤ tol)
    (hu : 0 < G.realGain m/P.lam P.b → η < G.realGain m/P.lam P.b)
    (hv : G.realGain m/P.lam P.b < 0 → η < -(G.realGain m/P.lam P.b)) :
    G.MotionAt m P δ j₀ (delayCost M |G.realGain m| K L δ) tol e := by
  let S := chainScale k m e
  have he : 0 < e := h.tiny.eps
  have h₀ := loss_one S.η
  have hz := (h.sublevel h₀).2
  obtain ⟨a,ha,hv'⟩ := h.locate h₀ hw
  obtain ⟨x,hx,Y,hY,ho,hx'⟩ := h.contact (h.correct h₀ hw).1 a ha
  have hr := (h.linear ha.1 hz hv' hx').trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  have hm : |x - P.b + G.realGain m/P.lam P.b * S.α^2| ≤ η*S.α^2 := by
    simp only [abs_one,Real.log_one,mul_zero,zero_sub,mul_neg,sub_neg_eq_add] at hr
    convert hr using 3
    dsimp only [S]
    ring
  have hb := h.side.lam_pos h.side.b_mem
  obtain ⟨hp,h₃,h₅⟩ := hc.motion_signs hb h.tiny.pos hu hv hm
  refine ⟨x,hx,Y,hY,ho,hm.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)),hp,h₃,h₅,?_⟩
  intro hn hk hj hq
  have h₄ := h.finer hw ha (h.displacement ha.1 hz hv') hx' (fourth_square hk hq.1 he)
    (fourth_price hk hq.1 hj he hd) (hf hn hk hq)
  rwa [div_div] at h₄

end Graded
end ReturnLaws
