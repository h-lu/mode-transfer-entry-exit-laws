module

public import Statement
public import Proofs.CornerEntry
public import Proofs.CornerGain
public import Proofs.WindowRelay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact cancellation of the two arbitrary exterior normalizations -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Pole Turning
variable {W : Window k}
local notation "F" => G.circle m
local notation "Q" => W.Q F 0
local notation "λ₀" => W.upperBranch F
local notation "q₀" => W.waveNumber F
local notation "J₁" => W.firstVariation F

namespace CornerPair
variable (hw : G.CornerPair m a b W)
include hw

open Window
variable {P : ℝ → Line k} {f : ℝ → Op k}

theorem single_log (he : EqOn f F (Icc s t)) (hr : Ready f e s t [W] P)
    (hg : W.strength F e = Real.exp (W.fixedLogGain F e)) :
    Real.log ((compose f e P t [W] s (axis G.lo)) G.hi) =
      G.rightValue m t - G.leftValue m s +
        (W.fixedLogGain F e - (G.logFactor m W.b - G.logFactor m W.a)) ∧
      W.phase f e = W.phase F e := by
  have ha := (hr.2 W (by simp)).1
  have hb := (hr.2 W (by simp)).2.1
  have hab := hw.family.span
  have hs : Ordered [W] s t := by
    refine ⟨ha.trans (hab.trans hb),by simp,fun U hu => ?_⟩
    obtain rfl : U = W := by simpa using hu
    exact ⟨ha,hab,hb⟩
  obtain ⟨hl,hu⟩ := hs.take (exterior_eqOn hr.1 he)
  have hv := exterior_nil.mp hu
  obtain ⟨hx,h₁⟩ := hl.2 s (left_mem_Icc.mpr ha.le)
  obtain ⟨hy,h₂⟩ := hv.2 t (right_mem_Icc.mpr hb.le)
  have h₃ := hl.unit (right_mem_Icc.mpr ha.le)
  have h₄ := hv.unit (left_mem_Icc.mpr hb.le)
  have hc := hw.chain
  obtain ⟨hn,hg'⟩ := hc.log_of_gain (hw.pair.2.2.2 (left_mem_Icc.mpr hab.le))
    (hw.pair.2.2.2 (right_mem_Icc.mpr hab.le)) h₃ h₄ hg
  obtain ⟨hp,hm⟩ := conversion_eqOn he ha hab hb e P
  refine ⟨?_,hp⟩
  rw [compose,compose,hm,convert_eq,hc.line_transport hl ha.le,hc.line_transport hv hb.le,
    outer_mul h₄.1.2.2,outer_mul h₃.1.2.2,hc.entry_log hx h₁ h₂
      (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hn) (Real.exp_pos _).ne'),
    Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hn) (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hn,Real.log_exp,Real.log_exp,hg']
  have h₅ := hc.left_value hx h₁
  have h₆ := hc.right_value hy h₂
  unfold linePrimitive at h₅ h₆ ⊢
  linear_combination h₅ + h₆

theorem single_error :
    ∃ C > 0, Small fun e => ∀ (s t : ℝ) (f : ℝ → Op k) (P : ℝ → Line k),
      EqOn f F (Icc s t) → Ready f e s t [W] P →
      |Real.log ((compose f e P t [W] s (axis G.lo)) G.hi) -
        (G.rightValue m t - G.leftValue m s)| ≤ C*e ∧
      |W.phase f e/e - (G.Jplus m * Real.sin (2*Real.pi/k)/e +
        Real.pi * (1 - 1/(k:ℝ)))| ≤ C*e := by
  obtain ⟨C,hC,hv⟩ := hw.gain_phase
  refine ⟨C,hC,?_⟩
  filter_upwards [hv] with e he s t f P hh hr
  obtain ⟨hl,hp⟩ := hw.single_log hh hr he.1.symm
  rw [hl,add_sub_cancel_left,hp]
  exact he.2

end CornerPair

end Graded
end ReturnLaws
