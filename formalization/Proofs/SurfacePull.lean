module

public import Statement
public import Proofs.SurfaceDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Pulling parameter estimates back to joint spatial derivatives -/

set_option synthInstance.maxHeartbeats 180000
namespace Surface
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x m e a b r ρ C K : ℝ} {i j k : ℕ}
abbrev Plane := ℝ × ℝ
variable {p : ℝ → ℝ → E} {g : ℝ → E} {U : Plane × E → F} {z : Plane}

def wedge (z : Plane) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 z)

theorem wedge_local {P : ℝ → Plane → Prop} (h : ∀ᶠ z' in wedge z, P z'.1 z'.2) :
    ∀ᶠ z' in wedge z, ∀ᶠ y in 𝓝 z'.2, P z'.1 y := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  filter_upwards [(show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ u from hu).prod_inl (𝓝 z),
    (eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 z, y ∈ v from hv)).prod_inr (𝓝[>] (0:ℝ))]
    with w hu' hv'
  exact hv'.mono fun y hy => h (a := (w.1,y)) ⟨hu',hy⟩

theorem wedge_fst (z : Plane) :
    Tendsto (fun w : ℝ × Plane => (w.1,w.2.1)) (wedge z) (tube z.1) :=
  tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)

theorem wedge_pos (z : Plane) : ∀ᶠ w in wedge z, 0 < w.1 :=
  (wedge_fst _).eventually (tube_pos _)

def atPoint (g : ℝ → E) (z : Plane) := (z,g z.1)

def pull (U : Plane × E → F) (g : ℝ → E) (z : Plane) := U (atPoint g z)

theorem at_limit (h : JetClose j p g z.1) :
    Tendsto (fun w => atPoint (p w.1) w.2) (wedge z) (𝓝 (atPoint g z)) :=
  tendsto_snd.prodMk_nhds (h.limit.comp (wedge_fst z))

theorem pull_model (h : ContDiffAt ℝ j g z.1) (hu : ContDiffAt ℝ j U (atPoint g z)) :
    ContDiffAt ℝ j (pull U g) z :=
  hu.comp z (f := atPoint g) (contDiffAt_id.prodMk (h.comp z contDiffAt_fst))

theorem pull_near (h : JetClose j p g z.1) (hu : ContDiffAt ℝ j U (atPoint g z)) :
    ∀ᶠ w in wedge z, ContDiffAt ℝ j (pull U (p w.1)) w.2 := by
  filter_upwards [(wedge_fst _).eventually h.regular,
    (at_limit h).eventually (hu.eventually (by simp))] with w hw ha
  exact pull_model hw ha

theorem pull_base (h : JetClose j p g z.1) (hu : ContDiffAt ℝ 1 U (atPoint g z)) :
    ∃ C > 0, ∀ᶠ w in wedge z, ‖(pull U (p w.1) - pull U g) w.2‖ ≤ C*w.1 := by
  obtain ⟨L,W,hW,hL⟩ := hu.exists_lipschitzOnWith
  obtain ⟨K,hK,hk⟩ := tube_bound h.value
  have hm : ContinuousAt (atPoint g) z :=
    continuousAt_id.prodMk (h.model.continuousAt.comp continuousAt_fst)
  refine ⟨(L:ℝ)*K+1,by positivity,?_⟩
  filter_upwards [(at_limit h).eventually (eventually_mem_set.mpr hW),
    (hm.eventually (eventually_mem_set.mpr hW)).prod_inr (𝓝[>] (0:ℝ)),
    (wedge_fst z).eventually hk,wedge_pos _] with w ha hb hc he
  apply (hL.norm_sub_le ha hb).trans
  rw [atPoint,atPoint,Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hc L.coe_nonneg).trans (by nlinarith)

def advance (U : Plane × E → F) (w : Plane × E × E) : Plane →L[ℝ] F :=
  (fderiv ℝ U (w.1,w.2.1)).comp ((ContinuousLinearMap.id ℝ Plane).prod
    ((ContinuousLinearMap.toSpanSingleton ℝ w.2.2).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))

theorem pull_derivative (hg : DifferentiableAt ℝ g z.1)
    (hu : DifferentiableAt ℝ U (atPoint g z)) :
    HasFDerivAt (pull U g) (pull (advance U) (fun x => (g x,deriv g x)) z) z :=
  hu.hasFDerivAt.comp z (f := atPoint g) ((hasFDerivAt_id _).prodMk
    (hg.hasDerivAt.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt))


theorem advance_smooth (hu : ContDiffAt ℝ (j+1:ℕ) U (atPoint g z)) :
    ContDiffAt ℝ j (advance U) (z,g z.1,deriv g z.1) := by
  have hd := (hu.fderiv_right (m := j) (by simp)).comp (z,g z.1,deriv g z.1)
    (f := fun w : Plane × E × E => (w.1,w.2.1)) (by fun_prop)
  apply hd.clm_comp
  let L := ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  let P := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := Plane) (F := Plane) (G := E) ℝ
  have hs : ContDiff ℝ ∞ (fun z : Plane × E × E =>
      (ContinuousLinearMap.id ℝ Plane,(L z.2.2).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
    contDiff_const.prodMk ((L.contDiff.comp contDiff_snd.snd).clm_comp contDiff_const)
  exact (P.contDiff.comp hs).contDiffAt.of_le (by simp)

theorem pull_step (h : JetClose (j+1) p g z.1)
    (hu : ContDiffAt ℝ 1 U (atPoint g z)) :
    ∀ᶠ w in wedge z, fderiv ℝ (pull U (p w.1) - pull U g) w.2 =
      (pull (advance U) (fun x => (p w.1 x,deriv (p w.1) x)) -
        pull (advance U) (fun x => (g x,deriv g x))) w.2 := by
  have hm : ContinuousAt (atPoint g) z :=
    continuousAt_id.prodMk (h.model.continuousAt.comp continuousAt_fst)
  have hd := hu.eventually (by simp)
  filter_upwards [(wedge_fst z).eventually h.regular,
    (at_limit h).eventually hd,(hm.eventually hd).prod_inr (𝓝[>] (0:ℝ)),
    (wedge_fst z).eventually ((h.model.eventually (by simp)).prod_inr (𝓝[>] (0:ℝ)))]
    with w ha hb hc he
  exact ((pull_derivative (ha.differentiableAt (by simp))
    (hb.differentiableAt one_ne_zero)).sub
      (pull_derivative (he.differentiableAt (by simp)) (hc.differentiableAt one_ne_zero))).fderiv


theorem pull_bound (h : JetClose i p g z.1)
    (hu : ContDiffAt ℝ (i+1:ℕ) U (atPoint g z)) :
    ∃ C > 0, ∀ᶠ w in wedge z,
      ‖iteratedFDeriv ℝ i (pull U (p w.1) - pull U g) w.2‖ ≤ C*w.1 := by
  induction i generalizing E F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact pull_base h (by simpa using hu)
  | succ i ih =>
    obtain ⟨C,hC,hb⟩ := ih ((h.mono (Nat.le_succ _)).pair h.diff) (advance_smooth hu)
    have hs := wedge_local (z := z) (P := fun e y =>
      fderiv ℝ (pull U (p e) - pull U g) y =
        (pull (advance U) (fun x => (p e x,deriv (p e) x)) -
          pull (advance U) (fun x => (g x,deriv g x))) y)
        (pull_step h (hu.of_le (by simp)))
    refine ⟨C,hC,?_⟩
    filter_upwards [hs,hb] with w hw hc
    rw [← norm_iteratedFDeriv_fderiv]
    exact (congrArg norm ((EventuallyEq.iteratedFDeriv ℝ hw i).self_of_nhds)).le.trans hc

theorem pull_bounds (h : JetClose j p g z.1)
    (hu : ContDiffAt ℝ (j+1:ℕ) U (atPoint g z)) :
    ∃ C > 0, ∀ᶠ w in wedge z, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (pull U (p w.1) - pull U g) w.2‖ ≤ C*w.1 := by
  have hh (i : Fin (j+1)) := pull_bound (h.mono (show i.val ≤ j by omega))
    (hu.of_le (m := (i.val + 1 : ℕ)) (by exact_mod_cast (by omega : i.val+1 ≤ j+1)))
  choose K hK hb using hh
  obtain ⟨C,hC⟩ := (finite_range K).bddAbove
  refine ⟨C,(hK 0).trans_le (hC (mem_range_self _)),?_⟩
  filter_upwards [eventually_all.mpr hb,wedge_pos z] with w hw he i hi
  exact (hw ⟨i,by omega⟩).trans (mul_le_mul_of_nonneg_right (hC (mem_range_self _)) he.le)

end Surface
end ReturnLaws

