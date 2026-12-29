module

public import Statement
public import Proofs.PhysicalControl
public import Proofs.GapUniform
public import Proofs.CutTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Common budgets for the regular pieces and the unperturbed terminal root -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

open Arc Plant
theorem LinearStage.along_bounds (h : P.LinearStage X δ e M N) (hp : P.EntrySide γ) :
    P.along δ P.u P.a ≤ (maxCarry M)^2 ∧ (P.along δ P.u P.a)⁻¹ ≤ (maxCarry M)^2 := by
  obtain ⟨hu,_,hv⟩ := hp.cuts onlyCut
  have hs : Icc P.a (P.left onlyCut) ⊆ P.regularSet := by
    intro x hx
    refine ⟨⟨hx.1,hx.2.trans (hp.left onlyCut).1.2⟩,fun j h' => ?_⟩
    rw [Subsingleton.elim j onlyCut] at h'
    exact h'.1.not_ge hx.2
  have ht : Icc (P.right onlyCut) P.u ⊆ P.regularSet := by
    intro x hx
    refine ⟨⟨(hp.right onlyCut).1.1.trans hx.1,hx.2.trans hp.uv⟩,fun j h' => ?_⟩
    rw [Subsingleton.elim j onlyCut] at h'
    exact h'.2.not_ge hx.1
  rw [hp.along_step (hp.unmixed_integrable h.data.corr) hu.le hs,
    along_regular hv.le ht,mul_inv,sq]
  have ha := h.scalars hu.le hs
  have hb := h.scalars hv.le ht
  have hc := max_pos M
  exact ⟨mul_le_mul ha.1 hb.1 (P.scalar_pos ..).le hc.le,
    mul_le_mul ha.2 hb.2 (inv_pos.mpr (P.scalar_pos ..)).le hc.le⟩

/-- The constants are chosen independently of the scale and of the point
in any of the three loss regimes. -/
structure PhysicalData (P : Passage n d 1) (X : ℝ → ℝ) (δ e γ χ : ℝ) (j : ℕ)
    (β M μ B N C ξ : ℝ) : Prop extends P.HitControl γ δ e χ M μ where
  base : EqOn (P.A X δ 0) P.A₀ (Icc P.a P.v)
  order : P.Order X δ j β
  coefficient : |P.E X δ j| ≤ B
  forward : P.along δ P.u P.a ≤ N
  backward : (P.along δ P.u P.a)⁻¹ ≤ N
  matched : P.Match X δ e χ (P.incidentAt X δ j e) C ξ
  budget : 4*μ ≤ ξ
  tail : slack (ξ/2) e ≤ e
  relative : 2*C*e ≤ 1/2

end Passage
end ReturnLaws
