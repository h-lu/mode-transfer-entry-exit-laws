module

public import Statement
public import Proofs.SpectralOpen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Localization at the limiting parameter -/

set_option synthInstance.maxHeartbeats 160000
namespace SmoothNear
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s t : Set E} {x : E}

theorem mono (h : SmoothNear f s) (ht : t ⊆ s) : SmoothNear f t := by
  obtain ⟨U,ho,hs,hf⟩ := h
  exact ⟨U,ho,ht.trans hs,hf⟩

theorem eventually (h : SmoothNear f s) (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := by
  obtain ⟨U,ho,hs,hf⟩ := h
  filter_upwards [ho.mem_nhds (hs hx)] with y hy
  exact hf.contDiffAt (ho.mem_nhds hy)

theorem at_point (h : SmoothNear f s) (hx : x ∈ s) : ContDiffAt ℝ ∞ f x :=
  (h.eventually hx).self_of_nhds

theorem of_eventually (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : SmoothNear f s := by
  let U := {x | ContDiffAt ℝ ∞ f x}
  exact ⟨interior U,isOpen_interior,fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx),
    fun x hx => (show ContDiffAt ℝ ∞ f x from interior_subset hx).contDiffWithinAt⟩
end SmoothNear

namespace Graded
variable {n g q k : ℕ} {G : Graded n g q} {a b u v : ℝ}

theorem Levels.restrict (h : G.Levels k a b) (hc : G.c ∈ Ioo u v)
    (hsub : Icc u v ⊆ Icc a b) : G.Levels k u v := by
  obtain ⟨hk,hg,_,hl,hh,h₁,h₂,h₃,h₄,hex,hs,hD,hU,hA,hR,hsh,r,hr,hw⟩ := h
  exact ⟨hk,hg,hc,hl,hh,h₁,h₂,h₃,h₄,hex,hs,hD.mono hsub,hU.mono hsub,
    hA.mono (fun _ h => ⟨h.1,h.2.1,hsub h.2.2⟩),
    hR.mono (fun _ h => ⟨h.1,hsub h.2⟩),
    fun x hx => hsh x (hsub hx),r,hr,fun ξ hξ x hx => hw ξ hξ x (hsub hx)⟩

theorem Levels.extremes (h : G.Levels k a b) :
    ∀ᶠ x in 𝓝 G.c, G.Extremes x := by
  obtain ⟨_,_,hc,_,_,_,_,_,_,⟨hl,ht,hb⟩,_,hD,_,_,_,hsh,_⟩ := h
  have hd := (hD.at_point (Ioo_subset_Icc_self hc)).continuousAt
  have hs (i : Fin g) : ContinuousAt (G.slope i) G.c :=
    (entry_cont i i).continuousAt.comp hd
  have he := Icc_mem_nhds hc.1 hc.2
  have high : ∀ᶠ x in 𝓝 G.c, Leader (G.D₀ x) (G.slope G.hi x) 0 := by
    apply ht.isolated_eventually hd (hs G.hi) G.hi
    filter_upwards [he] with x hx
    exact ⟨fun j hj => ((hsh x hx).2 _ j).2.1 (Or.inr rfl) hj |>.1,rfl⟩
  have low : ∀ᶠ x in 𝓝 G.c, Leader (-G.D₀ x) (-G.slope G.lo x) 0 := by
    refine Leader.isolated_eventually (A := fun x => -G.D₀ x)
      (l := fun x => -G.slope G.lo x) (p := G.c) hb hd.neg (hs G.lo).neg G.lo ?_
    filter_upwards [he] with x hx
    rw [show mat (-G.D₀ x) = -mat (G.D₀ x) from map_neg _ _]
    refine ⟨fun j hj => ?_,rfl⟩
    rw [Matrix.neg_apply,(((hsh x hx).2 _ j).2.1 (Or.inl rfl) hj).1,neg_zero]
  exact ((hs G.lo).eventually_lt (hs G.hi) hl).and (high.and low)


theorem Levels.separated (h : G.Levels k a b) :
    ∀ᶠ x in 𝓝 G.c, Separated g (G.baseMat 0 x) := by
  obtain ⟨_,_,hc,_,_,_,_,_,_,_,hs,_,_,hA,hR,_,r,hr,hw⟩ := h
  have hc' := Ioo_subset_Icc_self hc
  have h₁ := (hA.at_point (x := (0,0,G.c)) ⟨rfl,rfl,hc'⟩).continuousAt
  have h₂ := (hR.at_point (x := (0,G.c)) ⟨rfl,hc'⟩).continuousAt
  have h₃ : ContinuousAt (G.A 0 0) G.c :=
    h₁.comp (f := fun x => (0,0,x)) (by fun_prop)
  have h₄ : ContinuousAt (G.R 0) G.c :=
    h₂.comp (f := fun x => (0,x)) (by fun_prop)
  have hi := inversePair_iff.mp (hw 0 (Metric.mem_ball_self hr) _ hc').1
  have h₅ : ContinuousAt ContinuousLinearMap.inverse (G.R 0 G.c) :=
    (hi.contDiffAt_map_inverse (n := ∞)).continuousAt
  exact Separated.eventually (A := G.baseMat 0) hs (((h₅.comp h₄).mul h₃).mul h₄)

theorem Levels.short (h : G.Levels k a b) :
    ∃ r > 0, G.Short k (G.c-r) (G.c+r) := by
  have hc := h.2.2.1
  have h₀ : ∀ᶠ x in 𝓝 G.c, x ∈ Icc a b := Icc_mem_nhds hc.1 hc.2
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (h₀.and (h.extremes.and h.separated))
  rw [Real.closedBall_eq_Icc] at hsub
  exact ⟨r,hr,h.restrict ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
    (fun _ hx => (hsub hx).1),fun _ hx => (hsub hx).2⟩

end Graded
end ReturnLaws

