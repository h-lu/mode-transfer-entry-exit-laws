module

public import Statement
public import Proofs.CornerPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Strict positivity of the real part of the desingularized reciprocal sum -/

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

theorem outside_Q (ht : t ∈ Ico W.a W.l ∪ Ioc W.r W.b) : 0 < Q t :=
  hw.turns.2.2.2.2.2.2.2.2 t ht

theorem inside_Q (ht : t ∈ Ioo W.l W.r) : Q t < 0 :=
  hw.turns.2.2.2.2.2.2.2.1 t ht

theorem outside_branch (ht : t ∈ Ico W.a W.l ∪ Ioc W.r W.b) :
    Leader (F t) (absc (F t)) 0 ∧ λ₀ t = ↑(absc (F t)) := by
  have ha := hw.turns.1
  have hb := hw.turns.2.2.1
  have hlr := hw.turns.2.1
  have hs : t ∉ Icc W.l W.r ∧ t ∈ Icc W.a W.b := by
    rcases ht with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨fun h => hy.not_ge h.1,hx,(hy.trans (hlr.trans hb)).le⟩
    exact ⟨fun h => hx.not_ge h.2,(ha.trans (hlr.trans hx)).le,hy⟩
  have hl := hw.simple_outside hs.1
  exact ⟨hl,(hw.branch hs.2).trans (hw.chain.at_leader hl)⟩

theorem outside_regular (ht : t ∈ Ico W.a W.l ∪ Ioc W.r W.b) :
    0 < (regular (gap G.slopes (λ₀ t) t) (q₀ t)).re ∧
      (regular (gap G.slopes (λ₀ t) t) (q₀ t)).im = 0 := by
  obtain ⟨hl,he⟩ := hw.outside_branch ht
  rw [he]
  apply regular_outside (hw.outside_Q ht)
  · rcases ht with ht|ht
    · exact (hw.chain.leader_side hw.negative hl
        (hw.chain.left_pole (ht.2.trans hw.range.left))).2.2
    exact (hw.chain.leader_side hw.negative hl
      (hw.chain.right_pole (hw.range.right.trans ht.1))).2.2
  rw [res_real,Complex.ofReal_im]

omit hw in
theorem classify (ht : t ∈ Icc W.a W.b) :
    (t = W.l ∨ t = W.r) ∨ t ∈ Ioo W.l W.r ∨ t ∈ Ico W.a W.l ∪ Ioc W.r W.b := by
  rcases lt_trichotomy t W.l with h|h|h
  · exact .inr (.inr (.inl ⟨ht.1,h⟩))
  · exact .inl (.inl h)
  rcases lt_trichotomy t W.r with u|u|u
  · exact .inr (.inl ⟨h,u⟩)
  · exact .inl (.inr u)
  exact .inr (.inr (.inr ⟨u,ht.2⟩))

theorem regular_pos (ht : t ∈ Icc W.a W.b) :
    0 < (regular (gap G.slopes (λ₀ t) t) (q₀ t)).re := by
  rcases classify ht with he|hi|ho
  · have hz : Q t = 0 := he.elim (fun h => h.symm ▸ hw.turns.2.2.2.1)
      (fun h => h.symm ▸ hw.turns.2.2.2.2.1)
    have hu : q₀ t = 0 := by simp [Window.waveNumber,hz,Turning.upper]
    rw [hu]
    exact regular_zero G.dim_pos (hw.not_pole ht) fun i => by
      simp only [gap,Complex.sub_im,hw.branch ht,(hw.range.ends t he).1,Complex.ofReal_im,sub_zero]
  · exact regular_inside G.dim_pos (hw.inside_Q hi) (fun i => by
      simp only [gap,Complex.sub_im,hw.branch ht,Complex.ofReal_im,sub_zero]
      exact hw.range.between _ hi)
  exact (hw.outside_regular ho).1

theorem normal_continuous :
    ContinuousOn (normal G.slopes λ₀ q₀) (Icc W.a W.b) := by
  apply normal_cont hw.family.branch_cont hw.family.wave_cont (fun _ => hw.branch_im)
    (fun _ => hw.not_pole) _ (fun _ => hw.shifted_product) (fun _ => hw.regular_pos)
  intro t ht hz
  rcases classify ht with he|hi|ho
  · exact hw.edge_res he ht
  · exact (upper_ne (hw.inside_Q hi).ne hz).elim
  exact (upper_ne (hw.outside_Q ho).ne' hz).elim

end CornerPair

end Graded
end ReturnLaws
