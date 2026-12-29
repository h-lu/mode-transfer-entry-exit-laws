module

public import Statement
public import Proofs.WindowPhysicalRoute
public import Proofs.ExteriorAxis
public import Proofs.GradeTriangular

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Axis readings for every allowed incoming and outgoing section -/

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
open scoped Real

theorem extreme_axis (hx : x ∈ Icc a b) (i : Fin g) (hi : i = G.lo ∨ i = G.hi) :
    G.D₀ x (axis i) = G.slope i x • axis i := by
  ext j
  change coordinate j (G.D₀ x (axis i)) = coordinate j (G.slope i x • axis i)
  rw [coord_mat,map_smul,coord_axis]
  by_cases hj : j = i
  · simp [hj,slope]
  simp [hj,((hp.short.shape hx).2 i j).2.1 hi (Ne.symm hj)]

theorem mark_uniform {i : Fin g} (f : ℝ → ℝ) {y : ℝ} (hf : Tendsto f atTop (𝓝 y))
    (hm : ∀ x ∈ Icc a b, ∀ᶠ B in 𝓝 (G.angular k m J (0,y,x)), Mark i B) :
    ∃ R : ℝ, Small fun r => ∀ t ≥ R, ∀ x ∈ Icc a b, Mark i (G.angular k m J (r,f t,x)) := by
  have hu : ∀ᶠ u in (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ), ∀ x ∈ Icc a b,
      Mark i (G.angular k m J (u.1,f u.2,x)) := by
    refine compact_filter (l := (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) (s := Icc a b)
      (P := fun (u : ℝ × ℝ) (x : ℝ) => Mark i (G.angular k m J (u.1,f u.2,x))) isCompact_Icc ?_
    intro x hx
    have ht : Tendsto (fun u : (ℝ × ℝ) × ℝ => (u.1.1,f u.1.2,u.2))
        (((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) ×ˢ 𝓝 x) (𝓝 (0,y,x)) :=
      ((tendsto_fst.comp tendsto_fst).mono_right nhdsWithin_le_nhds).prodMk_nhds
        ((hf.comp (tendsto_snd.comp tendsto_fst)).prodMk_nhds tendsto_snd)
    exact ht.eventually ((hp.short.angular_smooth hx 0 y m J).continuousAt.eventually (hm x hx))
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp hu
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hV
  exact ⟨R,mem_of_superset hU fun r hr t ht => he (a := (r,t)) ⟨hr,hR t ht⟩⟩

theorem marks (hh : 0 < h) :
    Small fun r => ∀ u v, G.Ends a b h u v →
      Mark G.lo (G.current k m J r ((powered k m r).t G.c u)) ∧
      Mark G.hi (G.current k m J r ((powered k m r).t G.c v)) := by
  have hl : Tendsto (fun t => Real.arctan (-t)) atTop (𝓝 (-(π/2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_neg_atTop_atBot
  have ht := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  obtain ⟨L,hL⟩ := hp.mark_uniform (i := G.lo) _ hl (by
    intro x hx
    rw [angular_left]
    apply near_mark (hp.short.2 x hx).1.2.2
    rw [neg_apply,neg_smul,hp.extreme_axis hx _ (Or.inl rfl)])
  obtain ⟨R,hR⟩ := hp.mark_uniform (i := G.hi) _ ht (by
    intro x hx
    rw [angular_right]
    exact near_mark (hp.short.2 x hx).1.2.1 (hp.extreme_axis hx _ (Or.inr rfl)))
  filter_upwards [ScaleLimit.pos,hL,hR,hp.sections hh (max L R)] with r hr h₁ h₂ hs u v he
  obtain ⟨hu,hv⟩ := hs u v he
  have hst : (powered k m r).t G.c u ≤ (powered k m r).t G.c v := by
    simp only [Scale.t,powered]
    exact div_le_div_of_nonneg_right (by linarith only [hh,he.1.2,he.2.1]) (pow_pos hr m).le
  have hl := sections_mem hr he (left_mem_Icc.mpr hst)
  have hj := sections_mem hr he (right_mem_Icc.mpr hst)
  have hd := h₁ _ (le_trans (le_max_left L R) (le_neg.mpr hu.le)) _ hl
  have hf := h₂ _ ((le_max_right L R).trans hv.le) _ hj
  rw [neg_neg] at hd
  change Mark _ (G.angular k m J (sweep m G.c r ((powered k m r).t G.c u))) at hd
  rw [hp.clock hr hl] at hd
  change Mark _ (G.angular k m J (sweep m G.c r ((powered k m r).t G.c v))) at hf
  rw [hp.clock hr hj] at hf
  exact ⟨hd.rescale (Real.cos_arctan_pos _),hf.rescale (Real.cos_arctan_pos _)⟩

end Powers

end Graded
end ReturnLaws
