module

public import Statement
public import Proofs.MotionPrice
public import Proofs.SignedGrowth
public import Proofs.PhysicalPosition

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Reading a nonvanishing signed cut through the physical mixed amplitude -/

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

def realGain (G : Graded n k 0) (m : ℕ) := G.Jplus m * Real.cos (G.rotation m)
def modeRate (G : Graded n k 0) (m : ℕ) (e : ℝ) := G.rate (chainOrder k m) (chainScale k m e)
def signal (G : Graded n k 0) (m : ℕ) (P : Passage n d 1) (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) (e : ℝ) :=
  G.incidentWeight P X δ j * G.response m (P.left onlyCut) (P.right onlyCut) e

namespace Chain
variable (hc : G.Chain m (P.left onlyCut) (P.right onlyCut))
include hc

theorem read_signal (ha : P.Aligned X δ G) (hg : 0 < γ) (hδ : 0 < δ) (hb : 0 < β)
    (hμ : 0 < μ) (hC : 0 < C)
    (hd : Small fun e => P.PhysicalData X δ e γ χ j₀ β M μ B N C τ)
    (R : ℝ) (hR : 0 < R) :
    G.incidentWeight P X δ j₀ ≠ 0 ∧
    ∃ K > 0, ∀ tol > 0, tol ≤ 1 → Small fun e => Window.Factor (G.response m u₀ v₀ e) R →
      Window.Factor (G.signal m P X δ j₀ e) K ∧
      Reading P (chainScale k m e) (G.modeRate m e) γ δ χ M μ C τ
        (chainPrice k m j₀ e (G.signal m P X δ j₀ e)) 1 (G.realGain m) |G.realGain m| tol := by
  obtain ⟨U,_,hu⟩ := hc.attached ha hg
  obtain ⟨e₀,hm,hv⟩ := (hd.and hu).exists
  have hw := (hv hm.side.entry hm.base).weight_ne hb hm.order
  let z := G.incidentWeight P X δ j₀
  have hz : Window.Factor z (max |z| |z⁻¹|) := ⟨hw,le_max_left ..,le_max_right ..⟩
  let K := max |z| |z⁻¹| * R
  refine ⟨hw,K,mul_pos hz.pos hR,fun tol ht ht' => ?_⟩
  obtain ⟨hh,he⟩ := hc.short.fixed_margin
  obtain ⟨_,_,hs⟩ := hc.physical hh
  have hx := hc.vanishing_space.pow 2
  rw [zero_pow two_ne_zero] at hx
  filter_upwards [hd,hu,hs tol ht,hc.cheap_price j₀ K ht,
    powered_small (P := Tiny) G.dim_pos hc.powers.tiny,ScaleLimit.pos,
    hx.eventually (gt_mem_nhds ht),hc.speed_limit.eventually (Ioo_mem_nhdsGT ht)]
    with e hD hU hS hp hT he' hα hη hR'
  have hy := hU hD.side.entry hD.base
  have hn : Window.Factor (G.signal m P X δ j₀ e) K := hz.mul hR'
  have hi := hS _ _ he
  refine ⟨hn,hD.toHitControl,hT,hδ,hμ,hC,hD.budget,hD.tail,hD.relative,?_,
    hi.1,le_rfl,?_,?_,price_ne k m j₀ he' hn.ne,hp _ hn,hα.le,hη.2.le,ht'⟩
  · have ht₀ := hy.signed_product hD.side.entry hD.rate he' hi.1 j₀
    rw [mul_one]
    exact ht₀ ▸ hD.matched.2
  · rw [hy.cost_shift hD.side.entry]
    exact hi.2.1
  simp only [loss,ite_eq_right one_ne_zero,abs_one,Real.log_one,mul_zero,WithTop.coe_le_coe]
  norm_num

end Chain

end Graded
end ReturnLaws
