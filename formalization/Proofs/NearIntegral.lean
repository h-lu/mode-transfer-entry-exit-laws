module

public import Statement
public import Proofs.NearPhase

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Extension to the line and the two-term integral asymptotics -/

namespace Oscillation
open Complex
variable {D : Oscillation} {u v M c ν h t : ℝ}

def tailPoly (M t : ℝ) := M + hK M * |t| + M * (2*M)/6 * |t|^3

def outsideK (u v M t : ℝ) :=
  ((min u v)^2)⁻¹ * (M*|t|^2 + hK M*|t|^3 + M*(2*M)/6*|t|^5)

theorem Hyp.leading_bound (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hh : 0 < h) (hl : h ≤ 1) (ξ t : ℝ) :
    ‖D.leadingFn h ξ t‖ ≤ tailPoly M t * bell c t := by
  rw [leadingFn,norm_mul]
  have h₀ : ‖D.H 0‖ ≤ M := by rw [H_zero]; exact (hd.direct 1 0).bound (center hu hv)
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by unfold tailPoly hK; positivity)
  · apply (norm_add_le _ _).trans
    apply add_le_add ((norm_add_le _ _).trans (add_le_add h₀ ?_))
    · rw [norm_mul,cubic,norm_mul,norm_mul,norm_neg,norm_div,norm_pow,norm_real,norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh,show ‖(6:ℂ)‖ = 6 by norm_num]
      have he := (hd.g_deriv hu hv).2.2
      calc
        _ ≤ M * (2*M/6 * 1 * |t|^3) := by gcongr
        _ = _ := by ring
    · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
      exact mul_le_mul (hd.H_deriv_bound hu hv)
        (mul_le_of_le_one_left (abs_nonneg _) hl) (by positivity) (hK_pos hm).le
  · rw [norm_exp]
    exact Real.exp_le_exp.mpr (hd.parabolic_re hu hv _ _)

theorem Hyp.outside_error (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hh : 0 < h) (hl : h ≤ 1) (ht : t ∉ Ioc (-u/h) (v/h)) :
    ‖D.leadingFn h (ν/h) t‖ ≤ h^2 * (outsideK u v M t * bell c t) := by
  have hp : 0 < min u v := lt_min hu hv
  have h₁ : min u v ≤ h * |t| := by
    by_cases hleft : -u/h < t
    · have hright := not_le.mp (fun h' => ht ⟨hleft,h'⟩)
      apply (min_le_right u v).trans
      nlinarith [(div_lt_iff₀ hh).mp hright,le_abs_self t]
    · apply (min_le_left u v).trans
      nlinarith [(le_div_iff₀ hh).mp (le_of_not_gt hleft),neg_le_abs t]
  have h₂ : 1 ≤ (h*|t|)^2 * ((min u v)^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    gcongr
  apply (hd.leading_bound hu hv hm hh hl _ _).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bell_pos c t).le
  calc
    _ ≤ (h*|t|)^2 * ((min u v)^2)⁻¹ * tailPoly M t :=
        le_mul_of_one_le_left (by unfold tailPoly hK; positivity) h₂
    _ = _ := by unfold outsideK tailPoly; ring


def majorant (u v M c t : ℝ) := (insideK u v M t + outsideK u v M t) * bell c t

theorem majorant_integrable (u v M : ℝ) (hc : 0 < c) : Integrable (majorant u v M c) := by
  have h₂ := bell_integrable hc 2
  have h₃ := bell_integrable hc 3
  have h₄ := bell_integrable hc 4
  have h₅ := bell_integrable hc 5
  have h₆ := bell_integrable hc 6
  unfold majorant insideK outsideK
  simp only [add_mul _ _ (bell c _),mul_assoc _ _ (bell c _)]
  exact (((h₂.const_mul _).add (h₄.const_mul _)).add (h₆.const_mul _)).add
    ((((h₂.const_mul _).add (h₃.const_mul _)).add (h₅.const_mul _)).const_mul _)

theorem Hyp.cut_error (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hh : 0 < h) (hl : h ≤ 1) (t : ℝ) :
    ‖(Ioc (-u/h) (v/h)).indicator (fun x => D.pathFn (h^2) (h*x)) t -
      D.leadingFn h (ν/h) t‖ ≤ h^2 * majorant u v M c t := by
  have ha := hErr_pos u v hm
  have hb := hLip_pos hu hv hm
  have hk := hK_pos hm
  have hp := bell_pos c t
  unfold majorant
  by_cases ht : t ∈ Ioc (-u/h) (v/h)
  · rw [indicator_of_mem ht]
    have hx : h*t ∈ Icc (-u) v := by
      rw [mul_comm]
      exact ⟨((div_lt_iff₀ hh).mp ht.1).le,(le_div_iff₀ hh).mp ht.2⟩
    apply (hd.inside_error hu hv hm hh hx).trans
    gcongr
    exact le_add_of_nonneg_right (by unfold outsideK; positivity)
  · rw [indicator_of_notMem ht,zero_sub,norm_neg]
    apply (hd.outside_error hu hv hm hh hl ht).trans
    gcongr
    exact le_add_of_nonneg_left (by unfold insideK; positivity)

theorem Hyp.leading_integrable (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (h ξ : ℝ) : Integrable (D.leadingFn h ξ) := by
  have he := moment_integrable hc (hd.g_deriv hu hv).1 ξ
  simp_rw [show D.leadingFn h ξ = _ from funext (D.leading_eq h ξ)]
  exact ((he 0).const_mul _).add ((((he 1).const_mul _).sub'
    ((he 3).const_mul _)).const_mul _)

theorem Hyp.leading_integral (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (h ξ : ℝ) :
    (h:ℂ) * (∫ t, D.leadingFn h ξ t) = D.nearValue h ξ := by
  have he := moment_integrable hc (hd.g_deriv hu hv).1 ξ
  simp_rw [leading_eq]
  rw [integral_add ((he 0).const_mul _) ((((he 1).const_mul _).sub'
    ((he 3).const_mul _)).const_mul _),integral_const_mul,integral_const_mul,
    integral_sub ((he 1).const_mul _) ((he 3).const_mul _),
    integral_const_mul,integral_const_mul]
  rfl


theorem Hyp.c_path (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) (e : ℝ) :
    ContinuousOn (D.pathFn e) (Icc (-u) v) := by
  have h₀ := center hu hv
  have h₁ : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, D.diff t) (Icc (-u) v) :=
    fun _ hx => (Volterra.primitive (hd.diffBound (band hu hv)).1.continuousOn h₀ hx).continuousWithinAt
  have h₂ : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, D.g t) (Icc (-u) v) :=
    fun _ hx => (Volterra.primitive (hd.gap (band hu hv)).1.continuousOn h₀ hx).continuousWithinAt
  exact ((hd.direct 1 0).1.continuousOn.mul (continuous_exp.comp_continuousOn h₁)).mul
    (continuous_exp.comp_continuousOn (h₂.neg.div_const _))

def pathK (u v M c : ℝ) := |∫ t, majorant u v M c t| + 1

theorem pathK_pos (u v M c : ℝ) : 0 < pathK u v M c := by unfold pathK; positivity

theorem Hyp.path_estimate (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hc : 0 < c) (hh : 0 < h) (hl : h ≤ 1) :
    ‖(∫ t in (-u)..v, D.pathFn (h^2) t) - D.nearValue h (ν/h)‖ ≤ pathK u v M c * h^3 := by
  let a := -u/h
  let b := v/h
  have ha : h*a = -u := mul_div_cancel₀ _ hh.ne'
  have hb : h*b = v := mul_div_cancel₀ _ hh.ne'
  have hab : a ≤ b := div_le_div_of_nonneg_right (band hu hv).le hh.le
  let f := fun x => D.pathFn (h^2) (h*x)
  let g := D.leadingFn h (ν/h)
  have hf : ContinuousOn f (Icc a b) :=
    (hd.c_path hu hv _).comp (by fun_prop : ContinuousOn (fun x => h*x) (Icc a b))
      (fun x hx => ⟨ha ▸ mul_le_mul_of_nonneg_left hx.1 hh.le,
        hb ▸ mul_le_mul_of_nonneg_left hx.2 hh.le⟩)
  have hi : Integrable ((Ioc a b).indicator f) :=
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hg := hd.leading_integrable hu hv hc h (ν/h)
  have he := norm_integral_le_of_norm_le ((majorant_integrable u v M hc).const_mul (h^2))
      (ae_of_all _ (hd.cut_error hu hv hm hh hl))
  rw [integral_sub hi hg,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab,integral_const_mul] at he
  have hx := intervalIntegral.smul_integral_comp_mul_left (a := a) (b := b)
    (D.pathFn (h^2)) h
  rw [ha,hb,real_smul] at hx
  rw [← hx,← hd.leading_integral hu hv hc h (ν/h),← mul_sub,norm_mul,
    norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply (mul_le_mul_of_nonneg_left he hh.le).trans
  rw [← mul_assoc,show h*h^2 = h^3 by ring,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

end Oscillation
end ReturnLaws

