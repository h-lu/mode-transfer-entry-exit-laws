module

public import Statement
public import Proofs.MassSurface
public import Proofs.ZeroPolar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A smooth, decreasing local branch of a regular level -/

namespace Shot

structure IncreasingAt (f : ℝ × ℝ → ℝ) (t d : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f (t,d)
  time : 0 < fderiv ℝ f (t,d) (1,0)
  height : 0 < fderiv ℝ f (t,d) (0,1)

namespace IncreasingAt
variable {f : ℝ × ℝ → ℝ} {t d : ℝ} (h : IncreasingAt f t d)
include h

theorem rectangle :
    ∃ a b r s, t ∈ Ioo a b ∧ d ∈ Ioo r s ∧
      (∀ y ∈ Ioo r s, StrictMonoOn (fun u => f (u,y)) (Ioo a b)) ∧
      StrictMonoOn (fun y => f (t,y)) (Ioo r s) := by
  have hc := h.smooth.continuousAt_fderiv (by simp)
  have hh (v : ℝ × ℝ) (hv : 0 < fderiv ℝ f (t,d) v) :
      ∀ᶠ z in 𝓝 (t,d), 0 < fderiv ℝ f z v :=
    (hc.clm_apply (continuousAt_const (y := v))).eventually (lt_mem_nhds hv)
  have hd := (h.smooth.of_le (m := 1) (by simp)).eventually (by simp)
  obtain ⟨U,hU,V,hV,hw⟩ := mem_nhds_prod_iff.mp (hd.and ((hh _ h.time).and (hh _ h.height)))
  obtain ⟨a,b,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨r,s,hy,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have h₁ (u) (h₀ : u ∈ Ioo a b) (y) (h₂ : y ∈ Ioo r s) :
      ∃ p > 0, HasDerivAt (fun x => f (x,y)) p u := by
    have ha := hw (show (u,y) ∈ U ×ˢ V from ⟨hu h₀,hv h₂⟩)
    exact ⟨_,ha.2.1, (ha.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
      (f := fun x => (x,y)) (l := f) (l' := fderiv ℝ f (u,y))
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))⟩
  have h₂ (y) (h₀ : y ∈ Ioo r s) : ∃ p > 0, HasDerivAt (fun x => f (t,x)) p y := by
    have ha := hw (show (t,y) ∈ U ×ˢ V from ⟨hu ht,hv h₀⟩)
    exact ⟨_,ha.2.2,(ha.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
      (f := fun x => (t,x)) (l := f) (l' := fderiv ℝ f (t,y))
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' y))⟩
  refine ⟨a,b,r,s,ht,hy,?_,?_⟩
  · intro y hh'
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun u h₀ => (h₁ _ h₀ y hh').choose_spec.2.continuousAt.continuousWithinAt)
    intro u h₀
    obtain ⟨p,hp,hd'⟩ := h₁ u (interior_subset h₀) y hh'
    rwa [hd'.deriv]
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun y h₀ => (h₂ _ h₀).choose_spec.2.continuousAt.continuousWithinAt)
  intro y h₀
  obtain ⟨p,hp,hd'⟩ := h₂ y (interior_subset h₀)
  rwa [hd'.deriv]

theorem branch :
    ∃ g : ℝ → ℝ, g t = d ∧ ContDiffAt ℝ ∞ g t ∧ deriv g t < 0 ∧
      ∀ᶠ x in 𝓝 t, f (x,g x) = f (t,d) := by
  have hd := h.smooth.differentiableAt (by simp)
  have hi : (fderiv ℝ f (t,d) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have he : HasFDerivAt (fun y => f (t,y))
        (fderiv ℝ f (t,d) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) d :=
      hd.hasFDerivAt.comp d (f := fun y => (t,y))
        ((hasFDerivAt_const t d).prodMk (hasFDerivAt_id _))
    rw [← he.fderiv]
    exact Oscillator.Atlas.scalar_inverse (by rw [deriv,he.fderiv]; exact h.height)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := h.smooth.implicitFunction hn hi
  have hg : g t = d := h.smooth.implicitFunction_apply_self hn hi
  have hc : ContDiffAt ℝ ∞ g t := h.smooth.contDiffAt_implicitFunction hn hi
  have hm : (fun x => f (x,g x)) =ᶠ[𝓝 t] (fun _ => f (t,d)) :=
    h.smooth.eventually_apply_implicitFunction hn hi
  refine ⟨g,hg,hc,?_,hm⟩
  have hh := (hasDerivAt_id' t).prodMk (hc.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt (fun x => f (x,g x)) (fderiv ℝ f (t,d) (1,deriv g t)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun x => (x,g x)) (l := f) (l' := fderiv ℝ f (t,d))
      (by rw [hg]; exact hd.hasFDerivAt) hh
  have he := hv.deriv.symm.trans hm.deriv_eq
  rw [deriv_const,show ((1:ℝ),deriv g t) = ((1:ℝ),0) + deriv g t • ((0:ℝ),(1:ℝ)) by
    ext <;> simp,map_add,map_smul,smul_eq_mul] at he
  by_contra! hp
  exact (add_pos_of_pos_of_nonneg h.time (mul_nonneg hp h.height.le)).ne' he

end IncreasingAt

variable {s : ℕ} {S : Shot s} {e d t C T ξ : ℝ}

theorem Model.increasing (F : S.Model e) (h : S.Sample T e d C ξ)
    (ht : t ∈ Icc (-T) T) (hh : S.Hit e d t) : IncreasingAt F.surface t d :=
  ⟨F.smooth h.stage hh,F.surface_time h ht hh,F.surface_height h ht hh⟩

end Shot
end ReturnLaws
