module

public import Statement
public import Proofs.PhysicalComparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Filters for the eligible current scales and the uniform action bound -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

theorem current_iff {F : Scale q → Passage n d 1 → Prop} :
    G.Current k K D X δ j β ζ L F ↔
    ∀ᶠ S in G.scales k ζ L, S.ξ ∈ K → (D S.ξ).Order X δ j β → F S (D S.ξ) := by
  rw [scales,eventually_inf_principal,eventually_comap,Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨r,hr,hh⟩
    refine ⟨r,hr,?_⟩
    rintro _ hd S rfl hs
    simp only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff] at hd
    exact hh S hs ((le_abs_self _).trans_lt hd.1) hd.2
  rintro ⟨r,hr,hh⟩
  refine ⟨r,hr,fun S hs he hξ => hh ?_ S rfl hs⟩
  simpa only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs.eps,max_lt_iff] using
    And.intro he hξ

theorem Coupled.comparisons (hg : G.Coupled K D X δ u v) (hs : G.Short k u v)
    (hγ : 0 < γ)
    (hc : ∀ᶠ S in G.scales k ζ L, G.Corridor k u v (G.margin u v) R₀ C₀ U V S) :
    ∀ᶠ S in G.scales k ζ L, S.ξ ∈ K → (D S.ξ).EntrySide γ →
      EqOn ((D S.ξ).A X δ 0) (D S.ξ).A₀ (Icc (D S.ξ).a (D S.ξ).v) →
      G.Comparison S (D S.ξ) X δ u v U := by
  obtain ⟨r,hr,hf⟩ := hg
  filter_upwards [hc,(G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr),
    (G.scale_xi k ζ L).eventually (ball_mem_nhds _ hr)] with S h₀ he hξ hi ha hb
  rw [dist_zero_right] at hξ
  obtain ⟨hl,ht,hA⟩ := hf S.ξ hi hξ
  exact h₀.comparison hs ha hγ hb hl ht (hA 0 ⟨le_rfl,hr.le⟩)
    (hA S.e ⟨h₀.phys.tiny.eps.le,le_of_lt he⟩)

theorem ActionLaw.controls (h : G.ActionLaw k u v (G.margin u v) ζ L R₀)
    (hs : G.Short k u v) (hr : ScaleRange k ζ L) (C₀ : ℝ) :
    ∃ W > 0, ∀ tol > 0, ∀ᶠ S in G.scales k ζ L, S.α^2 ≤ tol ∧ S.η ≤ tol ∧
      |G.change k S| ≤ W ∧
      Growth (G.plusRate k R₀ C₀ S) (G.lam S.ξ) u v S.α (G.change k S) W tol := by
  obtain ⟨W,hw,hf⟩ := h.2 C₀
  refine ⟨W,hw,fun tol ht => ?_⟩
  filter_upwards [uniform_iff.mp (hf tol ht),hs.tiny hr] with S he hS
  obtain ⟨ha,_,hb,_,hc,hd⟩ := he _ _ hs.fixed_margin.2
  have hh := norm_integral_le_integral_norm (μ := volume) (G.density k S)
  simp only [Real.norm_eq_abs] at hh
  exact ⟨(pow_le_of_le_one hS.pos.le hS.alpha (by decide : (2 : ℕ) ≠ 0)).trans ha.le,
    hb.le,hh.trans hc,hd⟩

end Graded
end ReturnLaws
