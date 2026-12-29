module

public import Statement
public import Proofs.PhysicalReading

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact entry at one chosen truncation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

/-- The exact dynamics, the formula for the matrix substituted at this
truncation, and the signed scalar residual use the same tests. -/
structure Measured (G : Graded n g q) (k : ℕ) (X : ℝ → ℝ) (j : ℕ)
    (u v R₀ C₀ depth R CK γ δ χ M μ C τ W D₀ tol : ℝ)
    (S : Scale q) (P : Passage n d 1) : Prop where
  exactEntry : Reading P S (G.plusRate k R₀ C₀ S) γ δ χ M μ C τ
    (G.cutCoefficient S P X δ u v j k) (G.tested k R₀ C₀ S u v) (G.change k S) W tol
  product : (P.withCut (G.plusRate k R₀ C₀ S)).substitute X δ j S.e
    (G.approx k R₀ C₀ R CK S u v) = fun t =>
    (G.cutCoefficient S P X δ u v j k * (G.B k S u v R * G.central k R₀ C₀ R CK S)) *
      P.carry δ t
  residual : |G.tested k R₀ C₀ S u v - G.B k S u v R * G.central k R₀ C₀ R CK S| ≤
    D₀ * (|G.B k S u v R * G.central k R₀ C₀ R CK S| * S.η + Real.exp (-depth/S.η))

theorem read_entry (h : P.PhysicalData X δ S.e γ χ j β M μ B N C τ)
    (hs : Tiny S) (hb : 0 < β) (hc : 0 < C) (hδ : 0 < δ) (hm : 0 < μ)
    (ha : S.α^2 ≤ tol) (he : S.η ≤ tol) (ht : tol ≤ 1)
    (hf : G.Comparison S P X δ u v U)
    (hh : |G.change k S| ≤ W)
    (hg : Growth (G.plusRate k R₀ C₀ S) (G.lam S.ξ) u v S.α (G.change k S) W tol)
    (hl : ↑(-1:ℝ) ≤ loss S.η (G.tested k R₀ C₀ S u v))
    (hp : ∀ z : ℝ, z ≠ 0 →
      |z| ≤ B*N*U^2 → |z|⁻¹ ≤ ((1/β)*N*U^2)/S.e^(j+(k-1)) →
      |costReal S.e z| ≤ tol*S.α^2) :
    Reading P S (G.plusRate k R₀ C₀ S) γ δ χ M μ C τ
      (G.cutCoefficient S P X δ u v j k) (G.tested k R₀ C₀ S u v) (G.change k S) W tol := by
  obtain ⟨h₁,h₂,h₃⟩ := price_bounds h hf hs hb k
  obtain ⟨hi,hg'⟩ := hf.shift hg h.side.entry
  refine ⟨h.toHitControl,hs,hδ,hm,hc,h.budget,h.tail,h.relative,?_,hi,hh,hg',hl,
    h₁,hp _ h₁ h₂ h₃,ha,he,ht⟩
  have hv := h.matched.2
  rw [hf.exact_product h.side.entry h.rate hs.pos hg.1 j] at hv
  exact hv

end Graded
end ReturnLaws
