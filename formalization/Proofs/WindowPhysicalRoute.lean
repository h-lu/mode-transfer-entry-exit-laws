module

public import Statement
public import Proofs.WindowSpacing
public import Proofs.ExteriorCompact
public import Proofs.ChainGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## All physical endpoints and every conversion on one common small-parameter range -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

namespace Powers
variable (hp : G.Powers k m J a b)
include hp

open Window

theorem all_windows (hw : Arrangement (G.modelLimit k m J) ws) :
    ∀ᶠ C : ℝ in atTop, Small fun r => ∀ W ∈ ws,
      Cross W (G.current k m J r) (powered k m r).η C := by
  have hc : ∀ᶠ C : ℝ in atTop, ∀ W ∈ ws, Small fun r =>
      Cross W (G.current k m J r) (powered k m r).η C := by
    apply (eventually_all_finite ws.finite_toSet).mpr
    intro W hW
    exact (hp.family (hw.2.1 W hW)).along
      (r := fun r => r) (tendsto_id.mono_left nhdsWithin_le_nhds) hp.eta_limit
  exact hc.mono fun _ hC => (eventually_all_finite ws.finite_toSet).mpr hC

omit hp in
theorem sections_mem {G : Graded n g 0} (hr : 0 < r) (he : G.Ends a b h u v)
    (ht : t ∈ Icc ((powered k m r).t G.c u) ((powered k m r).t G.c v)) :
    G.c+r^m*t ∈ Icc a b := by
  have hu := ht.1
  have hv := ht.2
  simp only [Scale.t,powered,div_le_iff₀ (pow_pos hr m),le_div_iff₀ (pow_pos hr m)] at hu hv
  constructor <;> linarith only [hu,hv,he.1.1,he.2.2]

theorem routes (hw : Arrangement (G.modelLimit k m J) ws) (hh : 0 < h) :
    ∀ᶠ C : ℝ in atTop, Small fun r => ∀ u v, G.Ends a b h u v →
      let S := powered k m r
      Route (G.current k m J r) S.η C (S.t G.c u) (S.t G.c v) ws ∧
      ContinuousOn (G.current k m J r) (Icc (S.t G.c u) (S.t G.c v)) := by
  obtain ⟨δ,hδ,R,_,hd⟩ := hw.spaced
  filter_upwards [hp.all_windows hw,hp.plain hw hδ] with C hc he
  filter_upwards [hc,he,hp.sections hh R,ScaleLimit.pos] with r hv hl hs hr u v hu
  have hx := hs u v hu
  obtain ⟨ho,ht⟩ := hd _ _ hx.1 hx.2
  have hi := fun (x : ℝ) (h : x ∈ Icc ((powered k m r).t G.c u) ((powered k m r).t G.c v)) =>
    sections_mem hr hu h
  refine ⟨route_of_pieces ho ht hv ?_,fun x hx =>
    ((hp.current_smooth hr hi).at_point hx).continuousAt.continuousWithinAt⟩
  exact fun x y hg hy => hl _ _ hg fun z hz => ⟨(hy hz).2,hi _ (hy hz).1⟩

end Powers

end Graded
end ReturnLaws
