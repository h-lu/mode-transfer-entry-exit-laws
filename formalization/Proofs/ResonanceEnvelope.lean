module

public import Statement
public import Proofs.ResonanceCost
public import Proofs.ResonancePeaks
public import Proofs.MotionRead

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Nonlinear oscillations about zero above every exponentially small target -/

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

open Resonant

def Alternates (k m : ℕ) (A : ℝ → ℝ) :=
  ∃ c ≠ 0, ∃ D, Peaks D ∧ Small fun e => |D e| = 2 →
    0 < A e * (c * D e) ∧ Passage.slack (chainScale k m e).α e < |A e|

theorem above_slack (he : 0 < e) (ha : 0 < α) (hp : p ≠ 0) (hK : K*α < 1)
    (ht : costReal e p ≤ K*α^2) : Passage.slack α e < |p| := by
  have hx := mul_lt_mul_of_pos_right hK ha
  rw [Passage.slack,← Real.exp_log (abs_pos.mpr hp),Real.exp_lt_exp,div_lt_iff₀ he]
  unfold costReal at ht
  linarith only [ht,hx]

theorem Chain.alternates (hc : G.Chain m u₀ v₀) (ha : P.Aligned X δ G) (hn : G.corner m < 0)
    (hg : 0 < γ) (hδ : 0 < δ) (hb : 0 < β) (hμ : 0 < μ) (hC : 0 < C)
    (hd : Small fun e => P.PhysicalData X δ e γ χ j₀ β M μ B N C τ) :
    Alternates k m (P.fixedAmp δ χ) := by
  obtain ⟨W,hw,_⟩ := hc.all_roots.2.2 hn
  obtain ⟨R,hR,hr⟩ := hc.stable_response (.inr ⟨hn,W,rfl,hw⟩) two_pos
  obtain ⟨hI,_,_,hs⟩ := hc.read_signal ha hg hδ hb hμ hC hd R hR
  obtain ⟨ε,hε,hq⟩ := ((show Small fun e => e ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
    (ScaleLimit.mul_small (|(0:ℝ)|+1+|G.realGain m|+2) hμ)).exists
  have hx := hc.vanishing_space.const_mul (3+|G.realGain m|)
  rw [mul_zero] at hx
  refine ⟨_,hI,_,hc.peaks hn hw,?_⟩
  filter_upwards [hr,hs ε hε.1 hε.2.le,hx.eventually (gt_mem_nhds one_pos)] with e hu hs hx he
  obtain ⟨hf,hr⟩ := hu he.ge
  have ht := (hs hf).2
  obtain ⟨hz,hi,hc'⟩ := ht.fixed_peak hq.le
  have hp : 0 < e^j₀ * (chainScale k m e).α^(k-1) :=
    mul_pos (pow_pos ht.tiny.eps _) (pow_pos ht.tiny.pos _)
  exact ⟨shift_sign hz hI hp hi hr,above_slack ht.tiny.eps ht.tiny.pos hz hx hc'⟩

end Graded
end ReturnLaws
