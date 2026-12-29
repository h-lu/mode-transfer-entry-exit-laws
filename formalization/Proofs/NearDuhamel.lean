module

public import Statement
public import Proofs.NearVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar variation of constants with a weighted error -/

namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem other_zero : other 0 = 1 := rfl
@[simp] theorem other_one : other 1 = 0 := rfl

def adjusted (D : Oscillation) (u e : ℝ) (y : ℂ) (i : Fin 2) (x : ℝ) :=
  D.wave u e y i x - (D.shift u e y i 0 x + D.shift u e y i 1 x)

def feed (D : Oscillation) (e : ℝ) (i : Fin 2) (t : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  D.kernel e i t x * (D.b i (other i) x * f x)

theorem Hyp.c_feed (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2) (ht : t ∈ Icc (-u) v)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-u) v)) :
    ContinuousOn (D.feed e i t f) (Icc (-u) v) :=
  (h.c_kernel e i ht).mul ((h.direct i _).1.continuousOn.mul hf)

theorem interaction_eq (D : Oscillation) (u e : ℝ) (y : ℂ) (i : Fin 2) (x : ℝ) :
    D.interaction u e y i x =
    D.b i i x * D.wave u e y i x + D.b i (other i) x * D.wave u e y (other i) x +
    (D.c i 0 x * conj (D.wave u e y 0 x) + D.c i 1 x * conj (D.wave u e y 1 x)) := by
  fin_cases i <;> simp [interaction,Fin.sum_univ_two] <;> ring

theorem Hyp.adjusted_deriv (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (he : 0 < e) (y : ℂ) (i : Fin 2) (ht : t ∈ Icc (-u) v) (hx : x ∈ Icc (-u) v) :
    ∃ p, HasDerivWithinAt (fun z => D.kernel e i t z * D.adjusted u e y i z) p
      (Icc (-u) v) x ∧
      ‖p - D.feed e i t (D.wave u e y (other i)) x‖ ≤
        e*(kernelK u v M * (2*errK M c)) * (discount (D.gap i) e t x * D.size u e y x) := by
  obtain ⟨p,hp,hp'⟩ := h.shift_deriv hm hc he y i 0 hx
  obtain ⟨q,hq,hq'⟩ := h.shift_deriv hm hc he y i 1 hx
  refine ⟨_,(h.kernel_rev e i ht hx).fun_mul
    ((h.ode he y i hx).fun_sub (hp.fun_add hq)),?_⟩
  rw [interaction_eq,feed]
  simp only [diagonal,adjusted]
  convert_to ‖-(D.kernel e i t x * ((e:ℂ)*(p+q)))‖ ≤ _ using 2
  · ring
  rw [norm_neg,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos he]
  calc
    _ ≤ kernelK u v M * discount (D.gap i) e t x *
        (e * (errK M c * D.size u e y x + errK M c * D.size u e y x)) := by
      have h₁ := h.kernel_le hm e i ht hx
      exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hp' hq')) he.le)
          (by positivity) ((norm_nonneg _).trans h₁)
    _ = _ := by ring

def duhamelK (u v M c : ℝ) := 2*quotientK M c + kernelK u v M * (2*quotientK M c) +
  kernelK u v M * (2*errK M c)

theorem duhamelK_pos (u v : ℝ) (hm : 0 < M) (hc : 0 < c) : 0 < duhamelK u v M c := by
  have := quotientK_pos hm hc
  have := kernelK_pos u v M
  have := errK_pos hm hc
  unfold duhamelK
  positivity


def convolution (D : Oscillation) (e : ℝ) (i : Fin 2) (t s : ℝ) (f : ℝ → ℝ) :=
  ∫ x in s..t, discount (D.gap i) e t x * f x

theorem conv_nonneg (D : Oscillation) (e : ℝ) (i : Fin 2) (hst : s ≤ t)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc s t, 0 ≤ f x) : 0 ≤ D.convolution e i t s f :=
  intervalIntegral.integral_nonneg hst (fun x hx =>
    mul_nonneg (discount_pos _ _ _ _).le (hf x hx))

theorem Hyp.adjusted_err (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (he : 0 < e) (y : ℂ) (i : Fin 2) (hx : x ∈ Icc (-u) v) :
    ‖D.wave u e y i x - D.adjusted u e y i x‖ ≤
      e * (2*quotientK M c) * D.size u e y x := by
  have hb (j : Fin 2) :
      ‖D.shift u e y i j x‖ ≤ e * quotientK M c * D.size u e y x := by
    rw [shift,norm_mul,norm_mul,norm_conj,norm_real,Real.norm_eq_abs,abs_of_pos he]
    have ha := h.quotient_le hm hc i j hx
    have hq := quotientK_pos hm hc
    have hz := D.wave_size u e y j x
    gcongr
  rw [adjusted,sub_sub_cancel]
  exact (norm_add_le _ _).trans (by linarith only [hb 0,hb 1])

theorem Hyp.duhamel (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (he : 0 < e) (y : ℂ) (i : Fin 2) (hs : s ∈ Icc (-u) v)
    (ht : t ∈ Icc (-u) v) (hst : s ≤ t) :
    ‖D.wave u e y i t - D.kernel e i t s * D.wave u e y i s -
      ∫ x in s..t, D.feed e i t (D.wave u e y (other i)) x‖ ≤
      e * duhamelK u v M c * (D.size u e y t + discount (D.gap i) e t s * D.size u e y s +
        D.convolution e i t s (D.size u e y)) := by
  have hr := norm_residual hs ht hst (h.c_feed e i ht (h.c_wave he y (other i)))
    (continuousOn_const.mul ((discount_rev_cont (h.c_gap i) e ht).mul (h.c_size he y)))
    (fun x hx => h.adjusted_deriv hm hc he y i ht hx)
  dsimp only [Pi.mul_apply] at hr
  rw [kernel_self,one_mul,intervalIntegral.integral_const_mul] at hr
  let K := D.kernel e i t s
  let A := D.adjusted u e y i
  let W := D.wave u e y i
  let J := ∫ x in s..t, D.feed e i t (D.wave u e y (other i)) x
  let z := D.size u e y
  let d := discount (D.gap i) e t s
  let w := D.convolution e i t s z
  have hd : 0 < d := discount_pos _ _ _ _
  have hw : 0 ≤ w := D.conv_nonneg _ _ hst (fun x _ => D.size_pos _ _ _ _)
  have hq := quotientK_pos hm hc
  have hk := kernelK_pos u v M
  have ha := errK_pos hm hc
  have h₁ : 2*quotientK M c ≤ duhamelK u v M c := by
    unfold duhamelK
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h₂ : kernelK u v M * (2*quotientK M c) ≤ duhamelK u v M c := by
    unfold duhamelK
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h₃ : kernelK u v M * (2*errK M c) ≤ duhamelK u v M c :=
    le_add_of_nonneg_left (by positivity)
  change ‖W t - K * W s - J‖ ≤ e * duhamelK u v M c * (z t + d * z s + w)
  rw [show W t - K * W s - J = (W t-A t) + -(K * (W s-A s)) + (A t-K*A s-J) by ring,
    mul_add,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (h.adjusted_err hm hc he y i ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ he.le) (D.size_pos _ _ _ _))
  · rw [norm_neg,norm_mul]
    calc
      _ ≤ kernelK u v M * d * (e * (2*quotientK M c) * z s) :=
        mul_le_mul (h.kernel_le hm _ _ ht hs) (h.adjusted_err hm hc he y i hs)
          (norm_nonneg _) (by positivity)
      _ = e * (kernelK u v M * (2*quotientK M c)) * (d * z s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ he.le)
        (mul_nonneg hd.le (D.size_pos _ _ _ _))
  · exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ he.le) hw)


theorem Hyp.feed_integral (h : D.Hyp u v M c ν) (hm : 0 < M) (e : ℝ)
    (i : Fin 2) (hs : s ∈ Icc (-u) v) (ht : t ∈ Icc (-u) v) (hst : s ≤ t)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-u) v)) :
    ‖∫ x in s..t, D.feed e i t f x‖ ≤
      (kernelK u v M*M) * D.convolution e i t s (fun x => ‖f x‖) := by
  unfold convolution
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hst
  · refine ae_of_all _ (fun x hx => ?_)
    have hx' := Icc_subset_Icc hs.1 ht.2 (Ioc_subset_Icc_self hx)
    rw [feed,norm_mul,norm_mul,mul_mul_mul_comm (kernelK _ _ _) M]
    exact mul_le_mul (h.kernel_le hm _ _ ht hx')
      (mul_le_mul_of_nonneg_right ((h.direct i _).bound hx') (norm_nonneg _))
      (by positivity) (mul_nonneg (kernelK_pos _ _ _).le (discount_pos _ _ _ _).le)
  · exact cII (continuousOn_const.mul ((discount_rev_cont (h.c_gap i) e ht).mul
      hf.norm)) hs ht

def rawK (u v M : ℝ) := kernelK u v M * (3*M*waveK u v M)

theorem rawK_pos (u v : ℝ) (hm : 0 < M) : 0 < rawK u v M := by
  have := kernelK_pos u v M
  have := waveK_pos u v M
  unfold rawK
  positivity

theorem Hyp.raw (h : D.Hyp u v M c ν) (hm : 0 < M) (he : 0 < e) (hy : ‖y‖ = 1)
    (i : Fin 2) (hs : s ∈ Icc (-u) v) (ht : t ∈ Icc (-u) v) (hst : s ≤ t) :
    ‖D.wave u e y i t - D.kernel e i t s * D.wave u e y i s‖ ≤
      rawK u v M * ∫ x in s..t, discount (D.gap i) e t x := by
  have h₀ : ∀ x ∈ Icc (-u) v, ∃ p,
      HasDerivWithinAt (fun z => D.kernel e i t z * D.wave u e y i z) p (Icc (-u) v) x ∧
      ‖p‖ ≤ rawK u v M * discount (D.gap i) e t x := by
    intro x hx
    refine ⟨_,(h.kernel_rev e i ht hx).fun_mul (h.ode he y i hx),?_⟩
    let Q := D.wave u e y i x
    let K := D.kernel e i t x
    let F := D.interaction u e y i x
    conv => lhs; arg 1; rw [diagonal]
    convert_to ‖K * (F - D.b i i x * Q)‖ ≤ _ using 2
    · unfold K Q F; ring
    rw [norm_mul,rawK,mul_right_comm (kernelK _ _ _)]
    apply mul_le_mul (h.kernel_le hm _ _ ht hx) _ (norm_nonneg _)
      (mul_nonneg (kernelK_pos _ _ _).le (discount_pos _ _ _ _).le)
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply le_trans (b := 2*M*D.size u e y x + M*D.size u e y x)
    · exact add_le_add (h.interaction_le e y i hx)
        (mul_le_mul ((h.direct i i).bound hx) (D.wave_size _ _ _ _ _) (norm_nonneg _) hm.le)
    · linarith only [mul_le_mul_of_nonneg_left (h.size_le hm he hy hx) hm.le]
  have hr := norm_increment hs ht hst
    (continuousOn_const.fun_mul (discount_rev_cont (h.c_gap i) e ht)) h₀
  dsimp only at hr
  rwa [kernel_self,one_mul,intervalIntegral.integral_const_mul] at hr

end Oscillation
end ReturnLaws

