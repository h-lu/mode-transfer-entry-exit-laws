module

public import Statement
public import Proofs.MotionHit
public import Proofs.PhysicalFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A single delay constant for all accuracies and all sufficiently small nonresonant parameters -/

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

theorem Chain.motion (hc : G.Chain m u₀ v₀) (ha : P.Aligned X δ G)
    (hg : 0 < γ) (hδ : 0 < δ) (hb : 0 < β) (ho : P.Order X δ j₀ β)
    (hd : UniformPhysical ({0} : Set (Vec 0)) (fun _ => P) X δ γ χ j₀ β)
    (W : Window k) (hη : 0 < η) :
    ∃ C > 0, ∀ tol > 0, Small fun e => G.AwayFromZeros m η e W → G.MotionAt m P δ j₀ C tol e := by
  obtain ⟨M,hM,μ,hμ,B,_,N,_,C,hC,τ,_,hd'⟩ := hd
  have h₀ : Small fun e => P.PhysicalData X δ e γ χ j₀ β M μ B N C τ :=
    hd'.mono fun _ he => he 0 rfl ho
  obtain ⟨e₀,h₁⟩ := h₀.exists
  obtain ⟨L,hL,hl⟩ := hc.fourth_shift ha hg h₁.side.entry h₁.base
  obtain ⟨R,hR,hr⟩ := hc.response_away W hη
  obtain ⟨_,K,hK,hs⟩ := hc.read_signal ha hg hδ hb hμ hC h₀ R hR
  refine ⟨delayCost M |G.realGain m| K L δ,
    delayCost_pos (one_pos.trans_le hM) (abs_nonneg _) hK hL δ,fun tol ht => ?_⟩
  obtain ⟨V,hV,hv,hp,hn⟩ := displacement_margin (G.realGain m) (P.lam P.b) ht
  obtain ⟨ε,hε,hw,hq⟩ := ((show Small fun e => e ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
    ((ScaleLimit.mul_small (|(0:ℝ)|+1+|G.realGain m|+2) hμ).and
      (ScaleLimit.mul_small (locationCost M 0 |G.realGain m| δ) hV))).exists
  filter_upwards [hr,hs ε hε.1 hε.2.le,hl] with e he he' hf h
  obtain ⟨hD,ht⟩ := he' (he h)
  exact hc.motion_hit ht hD hf hw.le hq.le hv hp hn

end Graded
end ReturnLaws
