module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Cauchy estimates after restriction to a real parameter space -/

namespace Extension
open Metric
variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {J : P →L[ℝ] E} {f : P → F} {g : E → F} {x : P} {y : E} {r R M : ℝ}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem derivative_le (hr : 0 < r)
    (hg : ∀ z ∈ closedBall y r, DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ M) :
    ‖fderiv ℂ g y‖ ≤ M/r := by
  obtain ⟨hd,hm⟩ := hg _ (mem_closedBall_self hr.le)
  have hM := (norm_nonneg _).trans hm
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let l (t : ℂ) := y + t • v
  have hl (t : ℂ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have hmem (t) (ht : t ∈ closedBall (0:ℂ) r) : l t ∈ closedBall y r := by
    simpa only [mem_closedBall_iff_norm,l,add_sub_cancel_left,norm_smul,hv,mul_one,sub_zero]
      using ht
  have hd' : DiffContOnCl ℂ (g ∘ l) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun t ht => ((hg _ (hmem t ht)).1.comp t (hl t).differentiableAt).differentiableWithinAt
  have hy : l 0 = y := by simp [l]
  have he : HasDerivAt (g ∘ l) (fderiv ℂ g y v) 0 := by
    rw [← hy]
    exact (hg _ (hmem 0 (mem_closedBall_self hr.le))).1.hasFDerivAt.comp_hasDerivAt _ (hl 0)
  rw [← he.deriv]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd'
    (fun t ht => (hg _ (hmem t (sphere_subset_closedBall ht))).2)

def tangent (J : P →L[ℝ] E) : (E →L[ℂ] F) →L[ℂ] P →L[ℝ] F := by
  let T : (E →L[ℂ] F) →ₗ[ℂ] P →L[ℝ] F :=
    { toFun := fun A => (A.restrictScalars ℝ).comp J
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine T.mkContinuous ‖J‖ (fun A => ?_)
  exact ((A.restrictScalars ℝ).opNorm_comp_le J).trans_eq
    (by rw [ContinuousLinearMap.norm_restrictScalars,mul_comm])

theorem tangent_apply (J : P →L[ℝ] E) (A : E →L[ℂ] F) :
    tangent J A = (A.restrictScalars ℝ).comp J := rfl

theorem tangent_le (hJ : ‖J‖ ≤ 1) (A : E →L[ℂ] F) :
    ‖tangent J A‖ ≤ ‖A‖ := by
  rw [tangent_apply]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact mul_le_of_le_one_right (norm_nonneg _) hJ

def Local (J : P →L[ℝ] E) (x : P) (R M : ℝ) (f : P → F) :=
  ∃ g : E → F, f =ᶠ[𝓝 x] g ∘ J ∧
    ∀ z ∈ closedBall (J x) R, ContDiffAt ℂ ∞ g z ∧ ‖g z‖ ≤ M

theorem Local.smooth (h : Local J x R M f) (hR : 0 ≤ R) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨g,he,hs⟩ := h
  have hd := (hs _ (mem_closedBall_self hR)).1.restrict_scalars ℝ
  exact (hd.comp x J.contDiff.contDiffAt).congr_of_eventuallyEq he

theorem Local.derive (h : Local J x (R+r) M f) (hJ : ‖J‖ ≤ 1) (hR : 0 ≤ R) (hr : 0 < r) :
    Local J x R (M/r) (fderiv ℝ f) := by
  obtain ⟨g,he,hs⟩ := h
  refine ⟨(tangent J) ∘ fderiv ℂ g,?_,?_⟩
  · apply (he.fderiv (𝕜 := ℝ)).trans
    filter_upwards [J.continuous.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (J x) (add_pos_of_nonneg_of_pos hR hr))] with t ht
    have hd := ((hs _ ht).1.differentiableAt (by simp)).hasFDerivAt
    exact ((hd.restrictScalars ℝ).comp t J.hasFDerivAt).fderiv
  intro y hy
  have hh (z) (hz : z ∈ closedBall y r) :
      ContDiffAt ℂ ∞ g z ∧ ‖g z‖ ≤ M := by
    apply hs
    apply mem_closedBall.mpr
    linarith only [dist_triangle z y (J x),mem_closedBall.mp hz,mem_closedBall.mp hy]
  have hd := (hh y (mem_closedBall_self hr.le)).1
  refine ⟨(tangent (F := F) J).contDiff.contDiffAt.comp y
    (hd.fderiv_right (by simp)),(tangent_le hJ _).trans ?_⟩
  exact derivative_le hr (fun z hz => ⟨(hh z hz).1.differentiableAt (by simp),(hh z hz).2⟩)

theorem Local.bound (n : ℕ) (hJ : ‖J‖ ≤ 1) (hr : 0 < r)
    (h : Local J x (n*r) M f) : ‖iteratedFDeriv ℝ n f x‖ ≤ M/r^n := by
  induction n generalizing F M with
  | zero =>
    obtain ⟨g,he,hs⟩ := h
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one,he.eq_of_nhds]
    exact (hs (J x) (mem_closedBall_self (by simp))).2
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h
    rw [← norm_iteratedFDeriv_fderiv]
    apply (ih (h.derive hJ (by positivity) hr)).trans
    exact le_of_eq (by rw [div_div,pow_succ'])

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem Local.mono (h : Local J x R M f) (hr : r ≤ R) : Local J x r M f := by
  obtain ⟨g,he,hs⟩ := h
  exact ⟨g,he,fun _ ht => hs _ (closedBall_subset_closedBall hr ht)⟩

end Extension
end ReturnLaws
