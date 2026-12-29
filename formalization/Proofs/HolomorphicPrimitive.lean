module

public import Statement
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Complex primitives on a convex neighborhood -/

namespace Holomorphic
open Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {U : Set ℂ} {a x : ℂ}

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem parameter {F F' : ℂ → ℝ → E} (hx : U ∈ 𝓝 x)
    (hc : ∀ z ∈ U, ContinuousOn (F z) (Icc 0 1))
    (hc' : ContinuousOn (Function.uncurry F') (U ×ˢ Icc 0 1))
    (hd : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun z => F z t) (F' z t) z) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1, F z t) (∫ t in (0:ℝ)..1, F' x t) x := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  have hcomp := (isCompact_closedBall x r).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn (hc'.mono (prod_mono hr' le_rfl))
  have hcc : ContinuousOn (F' x) (Icc 0 1) :=
    hc'.comp (f := fun t => (x,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_of_mem_nhds hx,ht⟩)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 1))
    (bound := fun _ => M) (F := F) (F' := F') (Metric.closedBall_mem_nhds x hr) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hx] with z hz
    exact ((hc z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ((hc x (mem_of_mem_nhds hx)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · exact (hcc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    exact hM (z,t) ⟨hz,Ioc_subset_Icc_self ht⟩
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    exact hd z (hr' hz) t (Ioc_subset_Icc_self ht)

def point (a x : ℂ) (t : ℝ) := a + t*(x-a)

theorem point_mem (hU : Convex ℝ U) (ha : a ∈ U) (hx : x ∈ U) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : point a x t ∈ U := by
  convert hU ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
  rw [point,← real_smul,sub_smul,one_smul,smul_sub]
  abel

@[simp] theorem point_zero (a x : ℂ) : point a x 0 = a := by simp [point]
@[simp] theorem point_one (a x : ℂ) : point a x 1 = x := by simp [point]

theorem point_time (a x : ℂ) (t : ℝ) : HasDerivAt (point a x) (x-a) t := by
  unfold point
  simpa only [ofRealCLM_apply,ofReal_one,one_mul] using ((ofRealCLM.hasDerivAt (x := t)).mul_const (x-a)).const_add a

theorem point_space (a x : ℂ) (t : ℝ) : HasDerivAt (fun z => point a z t) (t:ℂ) x := by
  simpa only [point,mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul (t:ℂ)).const_add a

def along (a : ℂ) (f : ℂ → E) (x : ℂ) := ∫ t in (0:ℝ)..1, (x-a) • f (point a x t)

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
@[simp] theorem along_self (a : ℂ) (f : ℂ → E) : along a f a = 0 := by simp [along]

theorem along_deriv (hU : Convex ℝ U) (ho : IsOpen U) (ha : a ∈ U) (hx : x ∈ U)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f U) :
    HasDerivAt (along a f) (f x) x := by
  let F := fun (z : ℂ) (t : ℝ) => (z-a) • f (point a z t)
  let F' := fun (z : ℂ) (t : ℝ) =>
    (z-a) • ((t:ℂ) • deriv f (point a z t)) + f (point a z t)
  have hpt : Continuous (fun p : ℂ × ℝ => point a p.1 p.2) := by unfold point; fun_prop
  have hm : MapsTo (fun p : ℂ × ℝ => point a p.1 p.2) (U ×ˢ Icc 0 1) U :=
    fun _ hp => point_mem hU ha hp.1 hp.2
  have hc := hf.continuousOn.comp hpt.continuousOn hm
  have hcd := (hf.deriv ho).continuousOn.comp hpt.continuousOn hm
  have hc' : ContinuousOn (Function.uncurry F') (U ×ˢ Icc 0 1) :=
    (((continuous_fst.sub continuous_const).continuousOn).smul
      ((continuous_ofReal.comp continuous_snd).continuousOn.smul hcd)).add hc
  have hd (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (deriv f (point a z t)) (point a z t) :=
    (hf.differentiableAt (ho.mem_nhds (point_mem hU ha hz ht))).hasDerivAt
  have hh : HasDerivAt (along a f) (∫ t in (0:ℝ)..1, F' x t) x := by
    apply parameter (F := F) (ho.mem_nhds hx) _ hc'
    · intro z hz t ht
      have h := ((hasDerivAt_id' z).sub_const a).fun_smul ((hd z hz t ht).scomp z
        (point_space a z t))
      rw [one_smul] at h
      exact h
    · intro z hz
      exact continuousOn_const.smul (hc.comp (f := fun t => (z,t))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hz,ht⟩))
  have ht (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => (t:ℂ) • f (point a x t)) (F' x t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := (ofRealCLM.hasDerivAt (x := t)).fun_smul
      ((hd x hx t ht).scomp t (point_time a x t))
    simp only [ofRealCLM_apply,ofReal_one,one_smul,Function.comp_apply] at h
    unfold F'
    rw [smul_comm]
    exact h
  have hc₁ : ContinuousOn (F' x) (Icc 0 1) :=
    hc'.comp (f := fun t => (x,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx,ht⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ht
    (hc₁.intervalIntegrable_of_Icc zero_le_one)] at hh
  simpa using hh

end Holomorphic
end ReturnLaws
