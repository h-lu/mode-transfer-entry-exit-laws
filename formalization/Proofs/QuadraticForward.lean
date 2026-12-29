module

public import Statement
public import Proofs.QuadraticSystem
public import Proofs.Decay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Forward propagation after normalization by the quadratic exponential -/

namespace Quadratic
open Complex
variable {e x s t M A B U V : ℝ} {κ : ℂ}
  {u v f g : ℝ → ℂ}
local notation "J" => Icc (0:ℝ) 1

theorem kernel_mass (r : RootRegime e) (hk : κ.re ≤ -1) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, ‖kernel e κ x t‖) ≤ 4 * weight e x := by
  have hr := r.root
  have he := r.pos
  have hs := add_pos_of_nonneg_of_pos hx hr
  have hc := (kernel_cont e κ x).norm.continuousOn (s := Icc 0 x)
  rcases le_total x (Real.sqrt e) with h|h
  · apply (integral_upper_const hx hc (c := 1) (fun t ht => by
      rw [kernel_swap]
      exact kernel_le he (by rw [neg_re]; linarith) ht.1 ht.2)).trans
    rw [weight,← mul_div_assoc,le_div_iff₀ hs]
    nlinarith [Real.sq_sqrt he.le]
  have hp := hr.trans_le h
  have hh : 0 < 2*e/x := by positivity
  apply (decay_right hh hx hc (C := 0) ?_).trans
  · rw [Real.exp_zero,one_mul,weight,← mul_div_assoc]
    field_simp
    linarith
  intro t ht
  rw [kernel_norm,Real.exp_le_exp,zero_sub,div_div_eq_mul_div,← neg_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 ht.2 2)),mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

theorem convolution_bound {F H : ℝ → ℂ} (hx : 0 ≤ x) (hc : ContinuousOn F (Icc 0 x))
    (hh : ∀ t ∈ Icc 0 x, ‖H t‖ ≤ A) (ha : 0 ≤ A)
    (hm : (∫ t in (0:ℝ)..x, ‖F t‖) ≤ M) :
    ‖∫ t in (0:ℝ)..x, F t * H t‖ ≤ M*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hm ha)
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le hx
  · exact Eventually.of_forall fun t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hh t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  · exact (hc.norm.mul continuousOn_const).intervalIntegrable_of_Icc hx

structure Forward (e : ℝ) (κ : ℂ) (M : ℝ) (f g u v : ℝ → ℂ) : Prop
    extends System e κ M f g u v, RootRegime e where
  sign : κ.re ≤ -1
  tiny : 16 * M^2 * Real.sqrt e ≤ 1
  decay : Real.exp (-0.5/e) ≤ Real.sqrt e * e

namespace Forward
variable (h : Forward e κ M f g u v)
include h

theorem phase : 1 ≤ ‖κ‖ := by
  linarith only [h.sign,neg_le_abs κ.re,abs_re_le_norm κ]

theorem forced (hx : x ∈ J) (hu : ∀ t ∈ J, ‖u t‖ ≤ U) :
    ‖v x - kernel e κ x 0 * v 0‖ ≤ 4*weight e x*(M*U) := by
  have h₀ : 0 ∈ J := left_mem_Icc.mpr zero_le_one
  have hU := (norm_nonneg _).trans (hu _ h₀)
  rw [h.v_step h₀ hx]
  apply convolution_bound hx.1 (kernel_cont _ _ _).continuousOn _
    (mul_nonneg h.mpos.le hU) (kernel_mass h.toRootRegime h.sign hx.1)
  intro t ht
  have ht' : t ∈ J := ⟨ht.1,ht.2.trans hx.2⟩
  rw [norm_mul]
  exact mul_le_mul (h.second t ht').1 (hu t ht') (norm_nonneg _) h.mpos.le

theorem homogeneous (hx : x ∈ J) :
    ‖∫ t in (0:ℝ)..x, kernel e κ t 0 * f t‖ ≤ 12*M*Real.sqrt e := by
  have hi : ‖∫ t in (0:ℝ)..x, kernel e (-κ) 0 t * f t‖ ≤
      8*M*weight e 0 + 4*M*(e * logScale e) := by
    apply parts h.toRootRegime h.phase le_rfl hx.2 hx.1
    · intro t ht
      have hd := kernel_deriv e (-κ) 0 t
      rw [neg_neg] at hd
      exact ⟨kernel_le h.pos (by rw [neg_re]; linarith [h.sign]) le_rfl ht.1,hd⟩
    · exact fun t ht => h.first t ⟨ht.1,ht.2.trans hx.2⟩
  simp_rw [kernel_swap e κ _ 0]
  linarith only [hi,mul_le_mul_of_nonneg_left
    (weight_root h.toRootRegime le_rfl) h.mpos.le,
    mul_le_mul_of_nonneg_left h.toRootRegime.log_root h.mpos.le]

theorem control (hx : x ∈ J) (hu : ∀ t ∈ J, ‖u t‖ ≤ U) :
    ‖u x - u 0 - (∫ t in (0:ℝ)..x, kernel e κ t 0 * f t) * v 0‖ ≤
      8*M^2*U * (e*logScale e) := by
  have hU := (norm_nonneg _).trans (hu _ (left_mem_Icc.mpr zero_le_one))
  have hm := h.mpos
  let F := fun t => kernel e κ t 0 * f t * v 0
  have hk : Continuous (fun t => kernel e κ t 0) := by unfold kernel; fun_prop
  have hc : ContinuousOn F J :=
    (hk.continuousOn.mul h.first.cont).mul continuousOn_const
  rw [← intervalIntegral.integral_mul_const]
  have hr : ‖u x - u 0 - ∫ t in (0:ℝ)..x, F t‖ ≤
      ∫ t in (0:ℝ)..x, 4*M^2*U*weight e t := by
    apply norm_residual (left_mem_Icc.mpr zero_le_one) hx hx.1 hc
      (continuousOn_const.fun_mul (cweight h.toRootRegime le_rfl))
    intro t ht
    refine ⟨_,(h.du _ ht).hasDerivWithinAt,?_⟩
    rw [show F t = f t * (kernel e κ t 0*v 0) by unfold F; ring,← mul_sub,norm_mul]
    exact (mul_le_mul (h.first _ ht).1 (h.forced ht hu) (norm_nonneg _) hm.le).trans_eq
      (by ring)
  rw [intervalIntegral.integral_const_mul] at hr
  apply hr.trans
  linarith only [mul_le_mul_of_nonneg_left (weight_bound h.toRootRegime le_rfl hx.2 hx.1)
    (show 0 ≤ M^2*U by positivity)]

omit h in
def data (M e : ℝ) (u v : ℝ → ℂ) := ‖u 0‖ + 12*M*Real.sqrt e * ‖v 0‖

theorem data_nonneg : 0 ≤ data M e u v :=
  add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    h.mpos.le) h.root.le) (norm_nonneg _))

theorem bounded (hx : x ∈ J) : ‖u x‖ ≤ 2*data M e u v := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) h.cu.norm
  have hh (y : ℝ) (hy : y ∈ J) : ‖u y‖ ≤ ‖u t‖ := hmax hy
  apply (hh x hx).trans
  let p := (∫ t in (0:ℝ)..t, kernel e κ t 0 * f t) * v 0
  have hp : ‖p‖ ≤ 12*M*Real.sqrt e*‖v 0‖ := by
    rw [show p = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (h.homogeneous ht) (norm_nonneg _)
  have hu : ‖u t-u 0-p‖ ≤ 8*M^2*‖u t‖*(e*logScale e) := h.control ht hh
  have hf := norm_add_le (u t-u 0-p) p
  have hg := norm_add_le (u t-u 0) (u 0)
  rw [sub_add_cancel] at hf hg
  have hm := h.mpos
  have hq := mul_le_mul_of_nonneg_left h.toRootRegime.log_root
    (show 0 ≤ M^2 * ‖u t‖ by positivity)
  unfold data
  linarith only [hp,hu,hf,hg,hq,mul_le_mul_of_nonneg_right h.tiny (norm_nonneg (u t))]

theorem error (hx : x ∈ J) :
    ‖u x - u 0 - (∫ t in (0:ℝ)..x, kernel e κ t 0 * f t) * v 0‖ ≤
      16*M^2*data M e u v * (e*logScale e) := by
  exact (h.control hx (fun _ ht => h.bounded ht)).trans_eq (by ring)

theorem end_small : ‖v 1‖ ≤ (8*M+1)*e*data M e u v := by
  have he := h.pos
  have hh := h.root
  have hm := h.mpos
  have hd := h.data_nonneg
  have hk : ‖kernel e κ 1 0‖ ≤ Real.sqrt e * e := by
    rw [kernel_norm,one_pow,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one]
    apply le_trans _ h.decay
    rw [Real.exp_le_exp]
    field_simp
    linarith [h.sign]
  have hw : weight e 1 ≤ e := div_le_self he.le (by linarith)
  have hl : Real.sqrt e * ‖v 0‖ ≤ data M e u v := by
    unfold data
    linarith only [norm_nonneg (u 0),mul_le_mul_of_nonneg_right h.size
      (mul_nonneg hh.le (norm_nonneg (v 0))),mul_nonneg hh.le (norm_nonneg (v 0))]
  have hf := h.forced (right_mem_Icc.mpr zero_le_one) (fun _ ht => h.bounded ht)
  have h₁ := norm_add_le (v 1-kernel e κ 1 0*v 0) (kernel e κ 1 0*v 0)
  rw [sub_add_cancel,norm_mul] at h₁
  linarith only [hf,h₁,mul_le_mul_of_nonneg_right hk (norm_nonneg (v 0)),
    mul_le_mul_of_nonneg_left hl he.le,mul_le_mul_of_nonneg_right hw (mul_nonneg hm.le hd)]

end Forward
end Quadratic
end ReturnLaws
