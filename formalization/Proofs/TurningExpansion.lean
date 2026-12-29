module

public import Statement
public import Proofs.TurningVariation
public import Proofs.ComplexTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Quadratic remainder for the signed action on a fixed window -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

variable {A B : ℝ → ℝ → ℝ} {e : ℝ}

theorem action_parts (hab : a ≤ b) (ha : ContinuousOn (A e) (Icc a b))
    (hb : ContinuousOn (B e) (Icc a b)) :
    action A B a b e = ↑(∫ t in a..b, A e t + positiveRoot (B e) t) +
      ↑(theta (B e) a b)*Complex.I := by
  let U := fun t => A e t + positiveRoot (B e) t
  let V := positiveRoot (fun t => -B e t)
  have hu : IntervalIntegrable (fun t => (U t:ℂ)) volume a b := (Complex.continuous_ofReal.comp_continuousOn
    (ha.add (root_cont hb))).intervalIntegrable_of_Icc (μ := volume) hab
  have hv : IntervalIntegrable (fun t => (V t:ℂ)*Complex.I) volume a b := ((Complex.continuous_ofReal.comp_continuousOn
    (root_cont hb.neg)).mul (continuousOn_const (c := Complex.I))).intervalIntegrable_of_Icc
      (μ := volume) hab
  have he : branchValue A B e = fun t => (U t:ℂ) + (V t:ℂ)*Complex.I := by
    ext1 t
    simp only [U,V,branchValue,upper,positiveRoot,sqrt_max,Complex.ofReal_add,add_assoc]
  unfold action
  rw [he,intervalIntegral.integral_add hu hv]
  simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal]
  rfl

theorem action_smooth (h : Profile B 0 a b)
    (ha : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ContDiffAt ℝ ∞ (action A B a b) 0 := by
  have hc : ContDiffAt ℝ ∞ (fun e => ∫ t in a..b, A e t) 0 := by
    apply smooth_average (F := A)
    rw [uIcc_of_le h.span.le]; exact ha
  have hd := (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hc.add h.growth)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0 h.phase).mul (contDiffAt_const (c := Complex.I)))
  apply hd.congr_of_eventuallyEq
  filter_upwards [fixed_cont ha,h.continuous] with e he hf
  rw [action_parts h.span.le he hf,intervalIntegral.integral_add
    (he.intervalIntegrable_of_Icc h.span.le) ((root_cont hf).intervalIntegrable_of_Icc h.span.le)]
  rfl

theorem first_error {f : ℝ → ℂ} {d : ℂ} (hc : ContDiffAt ℝ ∞ f 0)
    (hd : HasDerivAt f d 0) :
    ∃ C > 0, Small fun e => ‖f e - f 0 - d * e‖ ≤ C * e^2 := by
  have hl : ContDiffAt ℝ 1 (deriv f) 0 :=
    (hc.fderiv_right (by simp : (1:ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  obtain ⟨C,U,hU,hC⟩ := hl.exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU
    ((hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)))
  have hb (t) (ht : t ∈ Icc 0 r) (hp : t < r) : t ∈ ball (0:ℝ) r := by
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using hp
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with e he
  have hi (t) (ht : t ∈ Icc 0 e) := hs (hb t ⟨ht.1,ht.2.trans he.2.le⟩ (ht.2.trans_lt he.2))
  rw [← hd.deriv]
  have hz : (0:ℝ) ∈ Icc 0 e := left_mem_Icc.mpr he.1.le
  have hn := complex_linear_error (f := f) (f' := deriv f) (M := C) C.coe_nonneg hz
    (right_mem_Icc.mpr he.1.le)
    (fun t ht => ((show ContDiffAt ℝ 1 f t from (hi t ht).2).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
    (fun t ht => by simpa only [dist_eq_norm,Real.norm_eq_abs, sub_zero] using
      hC.dist_le_mul _ (hi t ht).1 _ (hi 0 hz).1)
  rw [abs_of_pos he.1] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem action_expansion (h : Profile B 0 a b)
    (ha : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ∃ C > 0, Small fun e => ‖action A B a b e - action A B a b 0 -
      (∫ t in a..b, variation A B t) * (e:ℂ)‖ ≤ C * e^2 :=
  first_error (action_smooth h ha) (action_variation h ha).2

end Turning
end ReturnLaws
