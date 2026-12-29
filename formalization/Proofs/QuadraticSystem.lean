module

public import Statement
public import Proofs.QuadraticParts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Equations on rays through the complex saddle -/

namespace Quadratic
open Complex
variable {e x s t M A B U V : ℝ} {κ : ℂ}
  {u v f g : ℝ → ℂ}
local notation "J" => Icc (0:ℝ) 1

def kernel (e : ℝ) (κ : ℂ) (x t : ℝ) :=
  exp (κ*((x:ℂ)^2-(t:ℂ)^2)/(2*e))

theorem kernel_swap (e : ℝ) (κ : ℂ) (x t : ℝ) :
    kernel e κ x t = kernel e (-κ) t x := by
  unfold kernel
  congr 1
  ring

@[simp] theorem kernel_self (e : ℝ) (κ : ℂ) (x : ℝ) : kernel e κ x x = 1 := by
  simp [kernel]

theorem kernel_norm (e : ℝ) (κ : ℂ) (x t : ℝ) :
    ‖kernel e κ x t‖ = Real.exp (κ.re * (x^2-t^2) / (2*e)) := by
  rw [kernel,norm_exp]
  congr 1
  rw [← ofReal_pow,← ofReal_pow,← ofReal_sub,← ofReal_ofNat,← ofReal_mul,
    div_ofReal_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]

theorem kernel_le (he : 0 < e) (hk : 0 ≤ κ.re) (hx : 0 ≤ x) (ht : x ≤ t) :
    ‖kernel e κ x t‖ ≤ 1 := by
  rw [kernel_norm,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk
    (sub_nonpos.mpr (pow_le_pow_left₀ hx ht _))) (by positivity)

theorem kernel_deriv (e : ℝ) (κ : ℂ) (x t : ℝ) :
    HasDerivAt (kernel e κ x) ((-κ)*t/e * kernel e κ x t) t := by
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  unfold kernel
  convert ((((ht.fun_pow 2).const_sub ((x:ℂ)^2)).const_mul κ).div_const (2*e:ℂ)).cexp using 1
  push_cast
  ring

theorem kernel_cont (e : ℝ) (κ : ℂ) (x : ℝ) : Continuous (kernel e κ x) :=
  continuous_iff_continuousAt.mpr fun t => (kernel_deriv e κ x t).continuousAt

def Coefficient (M : ℝ) (f : ℝ → ℂ) :=
  ∀ x ∈ J, ‖f x‖ ≤ M ∧ ∃ p, HasDerivAt f p x ∧ ‖p‖ ≤ M

theorem Coefficient.cont (h : Coefficient M f) : ContinuousOn f J := by
  intro x hx
  obtain ⟨_,hd,_⟩ := (h x hx).2
  exact hd.continuousAt.continuousWithinAt

structure System (e : ℝ) (κ : ℂ) (M : ℝ) (f g u v : ℝ → ℂ) : Prop where
  size : 1 ≤ M
  first : Coefficient M f
  second : Coefficient M g
  du : ∀ x ∈ J, HasDerivAt u (f x * v x) x
  dv : ∀ x ∈ J, HasDerivAt v (κ*x/e * v x + g x * u x) x

namespace System
variable (h : System e κ M f g u v)
include h

theorem cu : ContinuousOn u J := fun _ hx => (h.du _ hx).continuousAt.continuousWithinAt
theorem cv : ContinuousOn v J := fun _ hx => (h.dv _ hx).continuousAt.continuousWithinAt
theorem mpos : 0 < M := one_pos.trans_le h.size

theorem integrating_factor (x : ℝ) (ht : t ∈ J) :
    HasDerivAt (fun s => kernel e κ x s * v s) (kernel e κ x t * (g t * u t)) t := by
  convert (kernel_deriv e κ x t).fun_mul (h.dv t ht) using 1
  ring

theorem u_step (hs : s ∈ J) (ht : t ∈ J) :
    u t - u s = ∫ x in s..t, f x * v x := by
  have hu := uIcc_subset_Icc hs ht
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hx => h.du _ (hu hx))
    (((h.first.cont.fun_mul h.cv).mono hu).intervalIntegrable)).symm

theorem v_step (hs : s ∈ J) (ht : t ∈ J) :
    v t - kernel e κ t s * v s = ∫ x in s..t, kernel e κ t x * (g x * u x) := by
  have hu := uIcc_subset_Icc hs ht
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => h.integrating_factor t (hu hx))
    ((((kernel_cont e κ t).continuousOn.fun_mul
      (h.second.cont.fun_mul h.cu)).mono hu).intervalIntegrable)
  rwa [kernel_self,one_mul,eq_comm] at hi

theorem amplitude (U V : ℝ) {a : ℂ} (hu : ∀ x ∈ J, ‖u x-a‖ ≤ U) (hv : ∀ x ∈ J, ‖v x‖ ≤ V)
    (hx : x ∈ J) :
    ‖g x*(u x-a)‖ ≤ M*U ∧
      ∃ p, HasDerivAt (fun t => g t*(u t-a)) p x ∧ ‖p‖ ≤ M*U+M^2*V := by
  obtain ⟨hg,p,hd,hp⟩ := h.second _ hx
  have h₁ := hu _ hx
  have h₂ := hv _ hx
  have h₃ := (h.first x hx).1
  have hm := h.mpos
  refine ⟨by rw [norm_mul]; gcongr,_,hd.fun_mul ((h.du _ hx).sub_const a),?_⟩
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul]
  apply add_le_add (by gcongr)
  rw [sq,mul_assoc]
  gcongr

end System
end Quadratic
end ReturnLaws
