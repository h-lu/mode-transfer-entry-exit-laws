module

public import Statement
public import Proofs.QuadraticSystem

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Backward propagation from the end of a ray to the saddle -/

namespace Quadratic
open Complex
variable {e x s t M A B U V : ℝ} {κ : ℂ}
  {u v f g : ℝ → ℂ}
local notation "J" => Icc (0:ℝ) 1

structure Backward (e : ℝ) (κ : ℂ) (M : ℝ) (f g u v : ℝ → ℂ) : Prop
    extends System e κ M f g u v, RootRegime e where
  phase : 1 ≤ ‖κ‖
  sign : 0 ≤ κ.re
  tiny : 100 * M^3 * Real.sqrt e ≤ 1

namespace Backward
variable (h : Backward e κ M f g u v)
include h

theorem power (p : ℕ) : 1 ≤ M^p := one_le_pow₀ h.size

theorem mpow {p q : ℕ} (hp : p ≤ q) : M^p ≤ M^q := pow_le_pow_right₀ h.size hp

theorem kernel_bound (hx : x ∈ J) (ht : x ≤ t) : ‖kernel e κ x t‖ ≤ 1 :=
  kernel_le h.pos h.sign hx.1 ht

theorem integrated (hx : x ∈ J) {a : ℂ} (hu : ∀ t ∈ J, ‖u t-a‖ ≤ U)
    (hv : ∀ t ∈ J, ‖v t‖ ≤ V) :
    ‖∫ t in x..1, kernel e κ x t * (g t*(u t-a))‖ ≤
      8*(M*U)*weight e x + 4*(M*U+M^2*V)*(e * logScale e) := by
  apply parts h.toRootRegime (κ := -κ) (by rw [norm_neg]; exact h.phase) hx.1 le_rfl hx.2
  · intro t ht
    exact ⟨h.kernel_bound hx ht.1,kernel_deriv e κ x t⟩
  · exact fun t ht => h.amplitude U V hu hv ⟨hx.1.trans ht.1,ht.2⟩

theorem forced (hx : x ∈ J) (hu : ∀ t ∈ J, ‖u t‖ ≤ U) (hv : ∀ t ∈ J, ‖v t‖ ≤ V) :
    ‖v x - kernel e κ x 1 * v 1‖ ≤
      8*(M*U)*weight e x + 4*(M*U+M^2*V)*(e * logScale e) := by
  have hi := h.integrated hx (a := 0) (by simpa using hu) hv
  rw [h.v_step (right_mem_Icc.mpr zero_le_one) hx,intervalIntegral.integral_symm,norm_neg]
  simpa only [sub_zero] using hi

theorem homogeneous (hx : x ∈ J) :
    ‖∫ t in x..1, f t * kernel e κ t 1‖ ≤ 12 * M * Real.sqrt e := by
  have hh : ‖∫ t in x..1, kernel e (-κ) 1 t * f t‖ ≤
      8*M*weight e x + 4*M*(e * logScale e) := by
    apply parts h.toRootRegime h.phase hx.1 le_rfl hx.2
    · intro t ht
      have ht' : t ∈ J := ⟨hx.1.trans ht.1,ht.2⟩
      have hd := kernel_deriv e (-κ) 1 t
      rw [neg_neg] at hd
      exact ⟨by rw [← kernel_swap]; exact h.kernel_bound ht' ht.2,hd⟩
    · exact fun t ht => h.first t ⟨hx.1.trans ht.1,ht.2⟩
  simp_rw [kernel_swap e κ _ 1,mul_comm (f _)]
  linarith only [hh,mul_le_mul_of_nonneg_left (weight_root h.toRootRegime hx.1) h.mpos.le,
    mul_le_mul_of_nonneg_left h.toRootRegime.log_root h.mpos.le]

theorem forced_uniform (hx : x ∈ J) (hu : ∀ t ∈ J, ‖u t‖ ≤ U)
    (hv : ∀ t ∈ J, ‖v t‖ ≤ U) :
    ‖v x - kernel e κ x 1 * v 1‖ ≤ 8*M^2*U * (weight e x + e*logScale e) := by
  have hU := (norm_nonneg _).trans (hu x hx)
  have he := h.pos
  have hl := h.log_pos
  have hw := weight_pos h.toRootRegime hx.1
  have hm := h.mpos
  have h₁ : M ≤ M^2 := by simpa using h.mpow (show 1 ≤ 2 by decide)
  have h₂ : 8*M*U ≤ 8*M^2*U := by gcongr
  have h₃ : 4*(M*U+M^2*U) ≤ 8*M^2*U := by linarith [mul_le_mul_of_nonneg_right h₁ hU]
  apply (h.forced hx hu hv).trans
  rw [mul_add (8*M^2*U),← mul_assoc 8 M U]
  exact add_le_add (mul_le_mul_of_nonneg_right h₂ hw.le)
    (mul_le_mul_of_nonneg_right h₃ (by positivity))

theorem displacement (hx : x ∈ J) (hu : ∀ t ∈ J, ‖u t‖ ≤ U)
    (hv : ∀ t ∈ J, ‖v t‖ ≤ U) :
    ‖u x-u 1‖ ≤ 12*M*Real.sqrt e * ‖v 1‖ + 24*M^3*U * (e*logScale e) := by
  let K := 8*M^3*U
  let F := fun t => f t * kernel e κ t 1 * v 1
  let H := fun t => K * (weight e t + e*logScale e)
  have hs := Icc_subset_Icc_left (b := (1:ℝ)) hx.1
  have hc : ContinuousOn F (Icc x 1) := by
    have hk : Continuous (fun t => kernel e κ t 1) := by unfold kernel; fun_prop
    exact ((h.first.cont.mono hs).mul hk.continuousOn).mul continuousOn_const
  have cH : ContinuousOn H (Icc x 1) :=
    continuousOn_const.mul ((cweight h.toRootRegime hx.1).add continuousOn_const)
  have hh : ‖u 1 - u x - ∫ t in x..1, F t‖ ≤ ∫ t in x..1, H t := by
    apply norm_residual (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2 hc cH
    intro t ht
    refine ⟨_,(h.du _ (hs ht)).hasDerivWithinAt,?_⟩
    rw [show F t = f t * kernel e κ t 1 * v 1 from rfl,mul_assoc,← mul_sub,norm_mul]
    apply (mul_le_mul (h.first _ (hs ht)).1 (h.forced_uniform (hs ht) hu hv)
      (norm_nonneg _) h.mpos.le).trans_eq
    unfold H K
    ring
  have hU := (norm_nonneg _).trans (hu x hx)
  have hm := h.mpos
  have he := h.pos
  have hl := h.log_pos
  have hi : (∫ t in x..1, H t) ≤ 24*M^3*U * (e*logScale e) := by
    unfold H
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      ((cweight h.toRootRegime hx.1).intervalIntegrable_of_Icc hx.2) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
    have hw := weight_bound h.toRootRegime hx.1 le_rfl hx.2
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 8*M^3*U),
      show 0 ≤ x*M^3*U*e*logScale e from by have := hx.1; positivity]
  have hf : ‖∫ t in x..1, F t‖ ≤ 12*M*Real.sqrt e * ‖v 1‖ := by
    unfold F
    rw [intervalIntegral.integral_mul_const,norm_mul]
    exact mul_le_mul_of_nonneg_right (h.homogeneous hx) (norm_nonneg _)
  rw [norm_sub_rev]
  have hi' := norm_add_le (u 1-u x-∫ t in x..1, F t) (∫ t in x..1, F t)
  rw [sub_add_cancel] at hi'
  linarith only [hi',hh,hf,hi]

theorem bounded (hu₁ : ‖u 1‖ ≤ 1) (hv₁ : ‖v 1‖ ≤ 1) :
    ∀ x ∈ J, ‖u x‖ ≤ 2 ∧ ‖v x‖ ≤ 2 := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (h.cu.norm.sup h.cv.norm)
  let A := max ‖u t‖ ‖v t‖
  have hu (x) (hx : x ∈ J) : ‖u x‖ ≤ A := (le_max_left _ _).trans (hm hx)
  have hv (x) (hx : x ∈ J) : ‖v x‖ ≤ A := (le_max_right _ _).trans (hm hx)
  have hA := (norm_nonneg _).trans (hu t ht)
  have hm₀ := h.mpos
  have hh := h.root
  have h₁ : 100 * M * Real.sqrt e ≤ 1 := by
    have hl : M ≤ M^3 := by simpa using h.mpow (show 1 ≤ 3 by decide)
    apply le_trans _ h.tiny
    gcongr
  have h₂ := mul_le_mul_of_nonneg_right h.tiny hA
  have h₃ : 100*M^2 * Real.sqrt e * A ≤ A := by
    have hl := h.mpow (show 2 ≤ 3 by decide)
    apply le_trans _ ((mul_le_mul_of_nonneg_right h.tiny hA).trans_eq (one_mul _))
    gcongr
  have hb : A ≤ 2 := by
    have h₄ : A ≤ 1 + 12*M*Real.sqrt e + 1/4*A := by
      apply max_le
      · have hf := norm_add_le (u t-u 1) (u 1)
        rw [sub_add_cancel] at hf
        linarith only [hf,h.displacement ht hu hv,hu₁,h₂,hA,
          mul_le_mul_of_nonneg_left h.toRootRegime.log_root
            (show 0 ≤ M^3*A by positivity),
          mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ M*Real.sqrt e by positivity)]
      · have hf := norm_add_le (v t-kernel e κ t 1*v 1) (kernel e κ t 1*v 1)
        rw [sub_add_cancel,norm_mul] at hf
        have hk := mul_le_mul (h.kernel_bound ht ht.2) hv₁ (norm_nonneg _) zero_le_one
        have hw := add_le_add (weight_root h.toRootRegime ht.1) h.toRootRegime.log_root
        linarith only [hf,hk,h.forced_uniform ht hu hv,h₃,hA,
          mul_le_mul_of_nonneg_left hw (show 0 ≤ M^2*A by positivity),
          show 0 ≤ M*Real.sqrt e by positivity]
    linarith only [h₄,h₁]
  exact fun x hx => ⟨(hu x hx).trans hb,(hv x hx).trans hb⟩

end Backward
end Quadratic
end ReturnLaws
