module

public import Statement
public import Proofs.MotionRead
public import Proofs.MotionPure
public import Proofs.MotionTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform fourth-order bounds before solving the nonlinear hit equation -/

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

theorem fourth_square (hk : k = 4) (hm : m = 1) (he : 0 < e) :
    ((chainScale k m e).α^2)^2 = e := by
  rw [← pow_mul,chainScale,← Real.rpow_mul_natCast he.le]
  norm_num [hk,hm,exponent]

theorem fourth_price (hk : k = 4) (hm : m = 1) (hj : j₀ = 0) (he : 0 < e)
    (hd : Window.Factor D K) :
    |costReal e (chainPrice k m j₀ e D) - 3*e*logScale e/4| ≤ K*e := by
  have hh := price_log k m j₀ he hd
  rw [show timeCoeff k m j₀ = 3/4 by norm_num [timeCoeff,hk,hm,hj,exponent]] at hh
  convert hh using 3
  ring

namespace Chain
variable (hc : G.Chain m (P.left onlyCut) (P.right onlyCut))
include hc

theorem fourth_shift (ha : P.Aligned X δ G) (hg : 0 < γ) (hp : P.EntrySide γ)
    (hb : EqOn (P.A X δ 0) P.A₀ (Icc P.a P.v)) :
    ∃ L > 0, Small fun e => G.corner m < 0 → k = 4 → G.Pure m u₀ v₀ →
      |P.cutShift (G.modeRate m e)| ≤ L*e := by
  by_cases hh : G.corner m < 0 ∧ k = 4
  · obtain ⟨hn,hk⟩ := hh
    obtain ⟨U,_,hu⟩ := hc.attached ha hg
    obtain ⟨h₁,_⟩ := hc.short.fixed_margin
    obtain ⟨L,hL,r,hr,hR⟩ := hc.fourth_integral hn hk h₁ (min_le_left ..) (min_le_right ..)
    refine ⟨L,hL,?_⟩
    filter_upwards [hu,ScaleLimit.pos,hc.vanishing_space.eventually (gt_mem_nhds hr)]
      with e he he' hs _ _ h
    have hx : 0 < (chainScale k m e).α := Real.rpow_pos_of_pos he' _
    rw [(he hp hb).cost_shift hp,modeRate,hc.pure_integral h he',abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hR _ ⟨hx,hs.le⟩) (sq_nonneg _)).trans_eq ?_
    rw [mul_left_comm,← sq,fourth_square hk h.1 he']
  exact ⟨1,one_pos,Eventually.of_forall fun _ hn hk => (hh ⟨hn,hk⟩).elim⟩

end Chain

end Graded
end ReturnLaws
