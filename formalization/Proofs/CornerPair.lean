module

public import Statement
public import Proofs.WindowBranch
public import Proofs.SignedRoots
public import Proofs.SignedPhase
public import Proofs.PoleSigns
public import Proofs.PoleNormal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The fixed coalescence interval for the homogeneous negative corner -/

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

structure CornerPair (G : Graded n k 0) (m : ℕ) (a b : ℝ) (W : Window k) : Prop where
  chain : G.Chain m a b
  negative : G.corner m < 0
  pair : G.OnePair m W
  range : G.PairRange m W.l W.r

theorem Chain.corner_pair (hc : G.Chain m a b) (hn : G.corner m < 0) :
    ∃ W, G.CornerPair m a b W := by
  obtain ⟨l,r,hr⟩ := hc.signed_range hn
  obtain ⟨W,hw,hl,hu⟩ := hc.one_pair hr
  exact ⟨W,hc,hn,hw,by rw [hl,hu]; exact hr⟩

namespace CornerPair
variable (hw : G.CornerPair m a b W)
include hw

theorem family : W.Family (fun _ => F) :=
  ⟨fun _ _ => Eventually.of_forall fun _ => (G.circle_cd m).contDiffAt.comp _ contDiffAt_snd,
    hw.pair.1.2.1 W (by simp)⟩

theorem turns : Turns Q W.a W.l W.r W.b := hw.family.turns_zero

theorem branch (ht : t ∈ Icc W.a W.b) : λ₀ t = G.leading m t := by
  apply Complex.ext
  · rw [(hw.family.limit ht).branch_re,hw.chain.absc_eq]
  · have he : W.Q F 0 t = W.disc F t / 4 := hw.family.Q_limit ht
    rw [← hw.chain.phase_height hw.pair ht,sqrt_max,← he]
    simp [Window.upperBranch,branchValue]

theorem branch_im (ht : t ∈ Icc W.a W.b) : 0 ≤ (λ₀ t).im := by
  rw [hw.branch ht]; exact (hw.chain.rightmost_sel t).1.1

theorem main_root (ht : t ∈ Icc W.a W.b) : (cp (F t)).eval (λ₀ t) = 0 := by
  rw [hw.branch ht]; exact hw.chain.root t

theorem not_pole (ht : t ∈ Icc W.a W.b) (i) : gap G.slopes (λ₀ t) t i ≠ 0 :=
  hw.chain.gap_ne (hw.main_root ht) i

theorem shifted_product (ht : t ∈ Icc W.a W.b) :
    (∏ i, (gap G.slopes (λ₀ t) t i - 2*q₀ t)) = ∏ i, gap G.slopes (λ₀ t) t i := by
  rw [hw.chain.gap_product (hw.main_root ht),
    ← hw.chain.gap_product ((hw.family.limit ht).other_root)]
  apply Finset.prod_congr rfl
  intro i _
  unfold gap
  exact sub_right_comm _ _ _

theorem edge_res (ht : t = W.l ∨ t = W.r) (hu : t ∈ Icc W.a W.b) :
    res (gap G.slopes (λ₀ t) t) = 0 := by
  rw [hw.chain.res_zero (hw.main_root hu),hw.branch hu,(hw.range.ends t ht).2]
  decide

theorem simple_outside (ht : t ∉ Icc W.l W.r) :
    Leader (F t) (absc (F t)) 0 := by
  rw [hw.chain.absc_eq]
  exact (hw.range.exterior t ht).2

end CornerPair

end Graded
end ReturnLaws
