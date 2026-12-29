module

public import Statement
public import Proofs.CornerRegular

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The real transport constant and the full phase jump at the cuts -/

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

def logFactor (G : Graded n k 0) (m : ℕ) (t : ℝ) :=
  logWeight (gap G.slopes (absc (G.circle m t)) t)

namespace CornerPair
variable (hw : G.CornerPair m a b W)
include hw

theorem outer_value (ht : t ∈ Ico W.a W.l ∪ Ioc W.r W.b)
    (hi : ∀ j, j ≠ i → t * G.slopes j < t * G.slopes i) :
    (normal G.slopes λ₀ q₀ t).re = G.logFactor m t + Real.log (Q t) / 4 ∧
    (normal G.slopes λ₀ q₀ t).im = (∑ j : Fin k, xi j * (-(Real.pi/2))) + xi i * Real.pi := by
  have hu := hw.outside_regular ht
  obtain ⟨hl,he⟩ := hw.outside_branch ht
  obtain ⟨hx,hy,_⟩ := hw.chain.leader_side hw.negative hl hi
  constructor
  · rw [normal,he,logFactor,Window.waveNumber,regular_eq _ (upper_ne (hw.outside_Q ht).ne')]
    exact primitive_re (hw.chain.leader_res hl) (hw.outside_Q ht)
  apply primitive_im hu.1 hu.2
  · intro j; simp [gap,he]
  · simpa only [gap,he,Complex.sub_re,Complex.ofReal_re] using sub_neg.mpr hx
  intro j hj
  simpa only [gap,he,Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (hy j hj)

theorem boundary :
    let d := normal G.slopes λ₀ q₀ W.b - normal G.slopes λ₀ q₀ W.a
    d.re = G.logFactor m W.b - G.logFactor m W.a +
      (Real.log (Q W.b) - Real.log (Q W.a)) / 4 ∧
    d.im = Real.pi * (1 - 1/(k:ℝ)) := by
  have ha := hw.turns.1
  have hb := hw.turns.2.2.1
  have hl := hw.outer_value (.inl ⟨le_rfl,ha⟩)
    (hw.chain.left_pole (ha.trans hw.range.left))
  have hr := hw.outer_value (.inr ⟨hb,le_rfl⟩)
    (hw.chain.right_pole (hw.range.right.trans hb))
  simp only [Complex.sub_re,Complex.sub_im,hl,hr,add_sub_add_left_eq_sub,
    endpoint_shift hw.chain.lo hw.chain.hi,and_true]
  ring

theorem away (ht : t ∈ Icc W.a W.b) (hne : t ≠ W.l ∧ t ≠ W.r) :
    Q t ≠ 0 ∧ q₀ t ≠ 0 ∧ res (gap G.slopes (λ₀ t) t) ≠ 0 := by
  have hx : Q t ≠ 0 := by
    rcases classify ht with he|hi|ho
    · exact (he.elim hne.1 hne.2).elim
    · exact (hw.inside_Q hi).ne
    exact (hw.outside_Q ho).ne'
  refine ⟨hx,upper_ne hx,?_⟩
  have hh := hw.regular_pos ht
  rw [Window.waveNumber,regular_eq _ (upper_ne hx)] at hh
  intro he
  simp [he] at hh

end CornerPair

end Graded
end ReturnLaws
