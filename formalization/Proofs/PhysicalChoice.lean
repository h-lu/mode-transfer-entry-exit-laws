module

public import Statement
public import Proofs.PhysicalExit
public import Proofs.GradePrecision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Common precision and exit laws at fixed endpoints -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

theorem Short.physical_exit (hs : G.Short k u v) (hg : G.Coupled K D X δ u v)
    (hγ : 0 < γ) (hδ : 0 < δ) (hβ : 0 < β) (hr : ScaleRange k ζ L)
    (hu : UniformPhysical K D X δ γ χ j β) :
    ∀ᶠ R₀ in atTop, 0 < R₀ ∧ ∀ᶠ C₀ in atTop, 0 < C₀ ∧
      ∀ depth > 0, ∃ R CK,
        G.Precision k u v (G.margin u v) ζ L R₀ C₀ depth R CK ∧
        G.ExitLaw k K D X δ j β ζ L u v R₀ C₀ depth R CK := by
  have hh := hs.fixed_margin.1
  obtain ⟨U,hU,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.corridor hh hr)).exists
  filter_upwards [hs.action_law hr hh,ht] with R₀ ha hR
  refine ⟨ha.1,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hR] with C₀ hp hC
  obtain ⟨V,hV,hS⟩ := ((eventually_gt_atTop (0:ℝ)).and hC).exists
  refine ⟨hp,fun depth hK => ?_⟩
  obtain ⟨R,CK,hp'⟩ := hs.precision_of_corridor hh hr hU hV ha.1 hS hK
  obtain ⟨_,hM,_,hm,_,_,_,_,_,hd,hw⟩ := uniform_measures hu hγ hδ hβ hs hr hg ha.2 hU hV hS hp'
  exact ⟨R,CK,hp',hw.exit_law hr hδ hM hm hd⟩

end Graded
end ReturnLaws
