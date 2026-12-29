module

public import Statement
public import Proofs.ComplexExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth extension across the zero parameter from flat norm estimates -/

namespace Extension
variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F} {s U : Set P} {x : P}

/-- The exceptional set need not be a single point. -/
structure Flat (s U : Set P) (f : P → F) : Prop where
  zero : ∀ x ∈ U, x ∈ s → f x = 0
  regular : ∀ x ∈ U, x ∉ s → ContDiffAt ℝ ∞ f x
  bound : ∀ n : ℕ, ∀ x ∈ U, x ∈ s → ∀ᶠ y in 𝓝 x, y ∉ s →
    ‖iteratedFDeriv ℝ n f y‖ ≤ ‖y-x‖^2

namespace Flat
variable (h : Flat s U f) (ho : IsOpen U)
include h ho

theorem hasDeriv (hx : x ∈ U) (hs : x ∈ s) : HasFDerivAt f (0 : P →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ho.mem_nhds hx,h.bound 0 x hx hs,Metric.ball_mem_nhds x hc] with y hy hb hd
  rw [h.zero x hx hs,zero_apply,sub_zero,sub_zero]
  by_cases hys : y ∈ s
  · rw [h.zero _ hy hys,norm_zero]
    positivity
  have hh := hb hys
  rw [norm_iteratedFDeriv_zero,sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.mp hd).le (norm_nonneg _))

theorem next : Flat s U (fderiv ℝ f) := by
  refine ⟨fun _ hx hs => (h.hasDeriv ho hx hs).fderiv,
    fun _ hx hs => (h.regular _ hx hs).fderiv_right (by simp),?_⟩
  intro n x hx hs
  simpa only [norm_iteratedFDeriv_fderiv] using h.bound (n+1) x hx hs

theorem differentiable : DifferentiableOn ℝ f U := by
  intro x hx
  by_cases hs : x ∈ s
  · exact (h.hasDeriv ho hx hs).differentiableAt.differentiableWithinAt
  exact ((h.regular _ hx hs).differentiableAt (by simp)).differentiableWithinAt

theorem smooth : ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using (h.differentiable ho).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨h.differentiable ho,by simp,ih (h.next ho)⟩

end Flat

theorem constant_jet {g : ℝ → F} {z : F} (h : ContDiffAt ℝ ∞ g 0)
    (hg : ∀ t ≤ 0, g t = z) {j : ℕ} (hj : 0 < j) : coeff j g = 0 := by
  have hs : ContDiffAt ℝ (j : ℕ∞ω) g 0 := h.of_le (by simp)
  have h₁ : EqOn g (fun _ => z) (Iic 0) := fun t ht => hg t ht
  rw [coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) hs self_mem_Ici,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic _) hs self_mem_Iic,
    iteratedDerivWithin_congr h₁ self_mem_Iic,iteratedDerivWithin_const,ite_eq_right hj.ne',smul_zero]

theorem at_zero {g : P × ℝ → F} (ho : IsOpen U)
    (h₀ : ∀ x ∈ U, ∀ e ≤ 0, g (x,e) = 0)
    (hr : Small fun e => ∀ x ∈ U, ContDiffAt ℝ ∞ g (x,e))
    (hb : ∀ n : ℕ, Small fun e => ∀ x ∈ U, ‖iteratedFDeriv ℝ n g (x,e)‖ ≤ e^2) :
    SmoothNear g (U ×ˢ {0}) := by
  obtain ⟨r,hr',hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  let V := U ×ˢ Iio r
  have hv : IsOpen V := ho.prod isOpen_Iio
  refine ⟨V,hv,prod_mono_right (singleton_subset_iff.mpr hr'),?_⟩
  apply Flat.smooth (s := {p : P × ℝ | p.2 ≤ 0}) _ hv
  refine ⟨fun x hx h => h₀ x.1 hx.1 x.2 h,
    fun x hx h => hs (show x.2 ∈ Ioo 0 r from ⟨not_le.mp h,hx.2⟩) x.1 hx.1,?_⟩
  intro n x hx hx'
  change x.2 ≤ 0 at hx'
  obtain ⟨δ,hδ,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hb n)
  have hδ' : x.2 < δ := hx'.trans_lt hδ
  filter_upwards [hv.mem_nhds hx,continuous_snd.continuousAt.preimage_mem_nhds
    (gt_mem_nhds hδ')] with y hy hd
  intro hy'
  have hp : 0 < y.2 := not_le.mp hy'
  have h := hb' (show y.2 ∈ Ioo 0 δ from ⟨hp,hd⟩) y.1 hy.1
  apply h.trans
  have hi := norm_snd_le (y-x)
  rw [Prod.snd_sub,Real.norm_eq_abs,abs_of_pos (hx'.trans_lt hp |> sub_pos.mpr)] at hi
  exact pow_le_pow_left₀ hp.le (by linarith only [hi,hx']) _

def into : ℝ × ℝ →L[ℝ] ℂ × ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst _ _ _)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd _ _ _))

theorem into_apply (x : ℝ × ℝ) : into x = ((x.1:ℂ),(x.2:ℂ)) := rfl

theorem into_le : ‖into‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [into_apply,Prod.norm_def]

theorem local_flat {g : ℝ × ℝ → ℂ} {S : Set ℝ} (ho : IsOpen S)
    (h₀ : ∀ x ∈ S, ∀ e ≤ 0, g (x,e) = 0)
    (hl : ∀ n : ℕ, Small fun e => ∀ x ∈ S,
      Local into (x,e) (e^2/4) (e^n) g) :
    SmoothNear g (S ×ˢ {0}) := by
  refine at_zero ho h₀ ?_ ?_
  · filter_upwards [hl 0] with e he
    exact fun x hx => (he x hx).smooth (by positivity)
  intro n
  let c : ℝ := 4*(n+1:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have ht : Small (fun e => c^n * e < 1) :=
    ((show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      (c^n)).eventually_lt_const (by simp)
  filter_upwards [hl (2*n+3),ht,self_mem_nhdsWithin] with e he ht' he'
  intro x hx
  have hp : 0 < e := he'
  have hr : n*(e^2/c) ≤ e^2/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hc (by norm_num)]
    unfold c
    nlinarith only [sq_nonneg e]
  apply (((he x hx).mono hr).bound n into_le (by positivity)).trans
  rw [div_le_iff₀ (by positivity),pow_add,pow_mul,div_pow]
  field_simp
  linarith only [ht']

end Extension
end ReturnLaws
