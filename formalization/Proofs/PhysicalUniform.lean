module

public import Statement
public import Proofs.PhysicalMeasured
public import Proofs.PhysicalCurrent
public import Proofs.PhysicalResidual
public import Proofs.PhysicalFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A single choice of constants on all eligible parameter sets -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

def UniformMeasures (G : Graded n g q) (k : ℕ) (K : Set (Vec q))
    (D : Vec q → Passage n d 1) (X : ℝ → ℝ) (j : ℕ)
    (β ζ L u v R₀ C₀ depth R CK γ δ χ M μ C τ W D₀ : ℝ) :=
  ∀ tol > 0, tol ≤ 1 → G.Current k K D X δ j β ζ L
    (G.Measured k X j u v R₀ C₀ depth R CK γ δ χ M μ C τ W D₀ tol)

theorem uniform_measures (hu : UniformPhysical K D X δ γ χ j β)
    (hγ : 0 < γ) (hδ : 0 < δ) (hβ : 0 < β)
    (hs : G.Short k u v) (hr : ScaleRange k ζ L) (hg : G.Coupled K D X δ u v)
    (ha : G.ActionLaw k u v (G.margin u v) ζ L R₀)
    (hU : 0 < U) (hV : 0 < V)
    (hc : ∀ᶠ S in G.scales k ζ L, G.Corridor k u v (G.margin u v) R₀ C₀ U V S)
    (hp : G.Precision k u v (G.margin u v) ζ L R₀ C₀ depth R CK) :
    ∃ M ≥ 1, ∃ μ > 0, ∃ C > 0, ∃ τ W, ∃ D₀ > 0,
      G.UniformMeasures k K D X j β ζ L u v R₀ C₀ depth R CK γ δ χ M μ C τ W D₀ := by
  obtain ⟨M,hM,μ,hm,B,hB,N,hN,C,hC,τ,_,hf⟩ := hu
  obtain ⟨W,_,hw⟩ := ha.controls hs hr C₀
  obtain ⟨_,_,h₁⟩ := physical_estimates hs.fixed_margin.1 hr hU hV hc
  obtain ⟨_,_,_,_,D₀,hD,ht⟩ := hp
  refine ⟨M,hM,μ,hm,C,hC,τ,W,U^2*D₀,by positivity,fun tol ht' hs' => current_iff.mpr ?_⟩
  filter_upwards [(G.scale_e k ζ L).eventually hf,hg.comparisons hs hγ hc,hc,
    hw tol ht',uniform_iff.mp (h₁ 1 one_pos),uniform_iff.mp ht,
    G.coefficient_log hr j hβ hB hN U ht'] with S hf' hh hc' hw' hl hq hz hi hj
  have hd := hf' S.ξ hi hj
  have hm' := hh hi hd.side.entry hd.base
  obtain ⟨hα,hη,hcst,hgrowth⟩ := hw'
  obtain ⟨_,_,_,hid,_,hl'⟩ := hl _ _ hs.fixed_margin.2
  exact ⟨read_entry hd hc'.phys.tiny hβ hC hδ hm hα hη hs' hm' hcst hgrowth hl' hz,
    hm'.approx_product hd.side.entry hid k j R₀ C₀ R CK,
    (hq _ _ hs.fixed_margin.2).scalar hc' hs.fixed_margin.2 hid⟩

end Graded
end ReturnLaws
