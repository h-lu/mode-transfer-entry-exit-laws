module

public import Statement
public import Proofs.NearFlow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform energy and scalar kernels of the normalized two-plane flow -/

namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}

theorem re_orderZero (D : Oscillation) (e : ℝ) (i : Fin 2) (x : ℝ) :
    (D.orderZero e i x).re = -D.gap i x / e := by
  rw [orderZero,div_ofReal_re,sub_re,ofReal_re,gap,neg_sub]

def energy (D : Oscillation) (u e : ℝ) (y : ℂ) (x : ℝ) :=
  ‖D.wave u e y 0 x‖^2 + ‖D.wave u e y 1 x‖^2

theorem Hyp.wave_component (h : D.Hyp u v M c ν) (he : 0 < e)
    (y : ℂ) (i : Fin 2) (hx : x ∈ Icc (-u) v) :
    ∃ p, HasDerivWithinAt (fun t => ‖D.wave u e y i t‖^2) p (Icc (-u) v) x ∧
      p ≤ 4*M*D.size u e y x * ‖D.wave u e y i x‖ := by
  refine ⟨_,(h.ode he y i hx).norm_sq,?_⟩
  rw [inner_add_right,Oscillator.diag_re,re_orderZero]
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (D.gap_nonneg i x)) he.le)
      (sq_nonneg ‖D.wave u e y i x‖)
  have hm := (real_inner_le_norm (D.wave u e y i x) (D.interaction u e y i x)).trans
    (mul_le_mul_of_nonneg_left (h.interaction_le e y i hx) (norm_nonneg _))
  linarith only [hn,hm]

def waveK (u v M : ℝ) := 2 + Real.exp (8*M*(u+v))

theorem waveK_pos (u v M : ℝ) : 0 < waveK u v M := by unfold waveK; positivity

theorem Hyp.size_le (h : D.Hyp u v M c ν) (hm : 0 < M) (he : 0 < e)
    (hy : ‖y‖ = 1) (hx : x ∈ Icc (-u) v) : D.size u e y x ≤ waveK u v M := by
  let F := D.energy u e y
  have H : F x ≤ F (-u) * Real.exp (8*M*x - 8*M*(-u)) := by
    apply exp_compare (g := fun t => 8*M*t) hx.1
    intro t ht
    have hs := Icc_subset_Icc (le_refl (-u)) hx.2
    obtain ⟨p,hp,h₁⟩ := h.wave_component he y 0 (hs ht)
    obtain ⟨q,hq,h₂⟩ := h.wave_component he y 1 (hs ht)
    refine ⟨p+q,8*M,(hp.fun_add hq).mono hs,?_,?_⟩
    · simpa using ((hasDerivAt_id' t).const_mul (8*M)).hasDerivWithinAt (s := Icc (-u) x)
    · unfold F energy
      unfold size at h₁ h₂
      linarith only [h₁,h₂,mul_nonneg hm.le
        (sq_nonneg (‖D.wave u e y 0 t‖ - ‖D.wave u e y 1 t‖))]
  have h₀ : F (-u) = 1 := by
    have hI (i : Fin 2) : D.wave u e y i (-u) = pair y 0 i := by
      rw [wave,(h.actual e _ (left_mem_Icc.mpr (hx.1.trans hx.2)) _).1]
      simp
    simp [F,energy,hI,hy]
  rw [h₀,one_mul] at H
  have h₃ : F x ≤ Real.exp (8*M*(u+v)) :=
    H.trans (Real.exp_le_exp.mpr (by nlinarith [hx.2]))
  unfold F energy at h₃
  unfold size waveK
  nlinarith [sq_nonneg (‖D.wave u e y 0 x‖-1/2),sq_nonneg (‖D.wave u e y 1 x‖-1/2)]


def kernelK (u v M : ℝ) := Real.exp (M*(u+v))

theorem kernelK_pos (u v M : ℝ) : 0 < kernelK u v M := Real.exp_pos _

@[simp] theorem kernel_self (D : Oscillation) (e : ℝ) (i : Fin 2) (x : ℝ) :
    D.kernel e i x x = 1 := by simp [kernel]

theorem Hyp.kernel_chain (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2)
    (ht : t ∈ Icc (-u) v) (hx : x ∈ Icc (-u) v) (hs : s ∈ Icc (-u) v) :
    D.kernel e i t x * D.kernel e i x s = D.kernel e i t s := by
  rw [kernel,kernel,kernel,← exp_add,add_comm]
  exact congrArg exp (intervalIntegral.integral_add_adjacent_intervals
    (cII (h.c_diag e i) hs hx) (cII (h.c_diag e i) hx ht))

theorem Hyp.kernel_rev (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2)
    (ht : t ∈ Icc (-u) v) (hx : x ∈ Icc (-u) v) :
    HasDerivWithinAt (D.kernel e i t) (D.kernel e i t x * -D.diagonal e i x)
      (Icc (-u) v) x := by
  refine HasDerivWithinAt.cexp ?_
  exact (Volterra.primitive (h.c_diag e i) ht hx).neg.congr
    (fun _ _ => intervalIntegral.integral_symm _ _) (intervalIntegral.integral_symm _ _)

theorem Hyp.c_kernel (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2)
    (ht : t ∈ Icc (-u) v) :
    ContinuousOn (D.kernel e i t) (Icc (-u) v) :=
  fun _ hx => (h.kernel_rev e i ht hx).continuousWithinAt

theorem Hyp.kernel_norm (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2)
    (ht : t ∈ Icc (-u) v) (hs : s ∈ Icc (-u) v) :
    ‖D.kernel e i t s‖ =
      Real.exp (∫ x in s..t, (D.b i i x).re) * discount (D.gap i) e t s := by
  have he : (fun x => (D.diagonal e i x).re) =
      fun x => (D.b i i x).re + -D.gap i x / e := by
    ext x
    rw [diagonal,add_re,re_orderZero,add_comm]
  rw [kernel,norm_exp,interval_re (cII (h.c_diag e i) hs ht),he,
    intervalIntegral.integral_add (f := fun x => (D.b i i x).re)
      (g := fun x => -D.gap i x / e) (cII (continuous_re.comp_continuousOn
      (h.direct i i).1.continuousOn) hs ht) (cII ((h.c_gap i).neg.div_const e) hs ht),
    intervalIntegral.integral_div,intervalIntegral.integral_neg,Real.exp_add]
  rfl

theorem Hyp.kernel_le (h : D.Hyp u v M c ν) (hm : 0 < M) (e : ℝ) (i : Fin 2)
    (ht : t ∈ Icc (-u) v) (hs : s ∈ Icc (-u) v) :
    ‖D.kernel e i t s‖ ≤ kernelK u v M * discount (D.gap i) e t s := by
  rw [h.kernel_norm e i ht hs]
  apply mul_le_mul_of_nonneg_right _ (discount_pos _ _ _ _).le
  apply Real.exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hs.2],
      by linarith [ht.2,hs.1]⟩) hm.le)
  intro x hx
  rw [Real.norm_eq_abs]
  exact (abs_re_le_norm _).trans
    ((h.direct i i).bound (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hx)))


end Oscillation
end ReturnLaws
