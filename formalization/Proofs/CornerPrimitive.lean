module

public import Statement
public import Proofs.CornerColumn
public import Proofs.CornerBoundary
public import Proofs.JumpIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact first variation as a difference of endpoint logarithms -/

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

theorem primitive_derivative (ht : t ∈ Ioo W.a W.b) (he : t ≠ W.l ∧ t ≠ W.r) :
    HasDerivAt (normal G.slopes λ₀ q₀) (J₁ t) t := by
  have hu : t ∈ Icc W.a W.b := Ioo_subset_Icc_self ht
  obtain ⟨hx,hn,hr⟩ := hw.away hu he
  have hq := hw.family.wave_deriv hu hx
  have hl := hw.family.branch_deriv hu hq
  have hh : ∀ᶠ s in 𝓝 t, s ∈ Icc W.a W.b := Icc_mem_nhds ht.1 ht.2
  have hv : ∀ᶠ s in 𝓝 t, W.headColumn F s G.lo = 1 :=
    hh.mono fun s hs => hw.family.head_one hs G.lo (hw.pair.2.2.2 hs)
  have hs : ∀ᶠ s in 𝓝 t, ∀ i, ↑(G.edge m i) * W.headColumn F s (finRotate k i) =
      gap G.slopes (λ₀ s) s i * W.headColumn F s i :=
    hh.mono fun _ h => hw.chain.vector_cycle hw.family h
  have hd := correction_rate (f := W.headColumn F) (c := fun i => (G.edge m i:ℂ))
    hw.chain.lo hv hl (hw.family.column_deriv hu hq) (hw.not_pole hu) hr hs
    (hw.chain.update_cycle hw.family hu hn (deriv q₀ t))
  apply (normal_deriv hl hq (hw.branch_im hu) (hw.not_pole hu) (hw.regular_pos hu) hn).congr_deriv
  rw [hd,Window.coefficient]

theorem total_variation : (∫ t in W.a..W.b, J₁ t) =
    normal G.slopes λ₀ q₀ W.b - normal G.slopes λ₀ q₀ W.a := by
  apply integral_finite_jumps {W.l,W.r} hw.family.span.le hw.normal_continuous
    hw.family.variation_integrable
  intro t ht hn
  exact hw.primitive_derivative ht (by simpa using hn)

theorem variation_value :
    let d := ∫ t in W.a..W.b, J₁ t
    d.re = G.logFactor m W.b - G.logFactor m W.a +
      (Real.log (Q W.b) - Real.log (Q W.a)) / 4 ∧
    d.im = Real.pi * (1 - 1/(k:ℝ)) := by
  rw [hw.total_variation]
  exact hw.boundary

end CornerPair

end Graded
end ReturnLaws
