module

public import Statement
public import Proofs.FrequencyGaussian
public import Proofs.QuadraticForward

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Deformation of the single transfer on the finite contour -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {a w : ℂ} {F : ℂ → ℂ}

def atten (e : ℝ) (w : ℂ) : ℂ := exp (-phase w/e)

theorem atten_norm (e : ℝ) (w : ℂ) :
    ‖atten e w‖ = Real.exp (-(w.re^2-w.im^2)/2/e) := by
  simp [atten,phase,norm_exp,pow_two,div_ofReal_re]
  ring

theorem atten_kernel (e t : ℝ) (w : ℂ) :
    kernel e (w^2) 0 t = atten e (t*w) := by
  unfold kernel atten phase
  congr 1
  simp
  ring

theorem atten_one (e : ℝ) (w : ℂ) :
    kernel e (w^2) 0 1 = atten e w := by simpa using atten_kernel e 1 w

def single (D : Oscillator) (e ν : ℝ) (w : ℂ) :=
  ∫ t in (0:ℝ)..1, kernel e (w^2) 0 t * (w * D.C (I*ν+t*w))

def Primitive (D : Oscillator) (e ν : ℝ) (F : ℂ → ℂ) :=
  ∀ s ∈ zone, HasDerivAt F (atten e (s-I*ν) * D.C s) s

theorem HolomorphicOnZone.primitive (h : D.HolomorphicOnZone) (hv : ν ∈ band) (e : ℝ) :
    ∃ F, D.Primitive e ν F := by
  obtain ⟨U,ho,hs,_,hc⟩ := h
  obtain ⟨r,hr,hu⟩ := zone_compact.exists_cthickening_subset_open ho hs
  have hk := Metric.self_subset_thickening hr zone
  have hl := (Metric.thickening_subset_cthickening r zone).trans hu
  let f (s : ℂ) := atten e (s-I*ν) * D.C s
  have hf : DifferentiableOn ℂ f (Metric.thickening r zone) := by
    exact DifferentiableOn.mul (by unfold atten phase; fun_prop) (hc.mono hl)
  exact ⟨Holomorphic.along (I*ν) f,fun s hx => Holomorphic.along_deriv
    (zone_convex.thickening r) Metric.isOpen_thickening (hk (zone_saddle hv)) (hk hx) hf⟩

theorem Primitive.line (h : D.Primitive e ν F) (ht : a+t*w ∈ zone) :
    HasDerivAt (fun t : ℝ => F (a+t*w))
      (atten e (a+t*w-I*ν) * (w * D.C (a+t*w))) t := by
  convert (h _ ht).comp t (((hasDerivAt_id' t).ofReal_comp.mul_const w).const_add a) using 1
  · rfl
  · simp; ring

theorem Primitive.single_eq (h : D.Primitive e ν F) (hj : D.JetBound M)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, I*ν+t*w ∈ zone) :
    D.single e ν w = F (I*ν+w) - F (I*ν) := by
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => F (I*ν+t*w))
        (kernel e (w^2) 0 t * (w * D.C (I*ν+t*w))) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simpa only [add_sub_cancel_left,atten_kernel] using h.line (hw t ht)
  obtain ⟨U,_,hu,_,hc⟩ := hj.1
  have hh : ContinuousOn (fun t : ℝ => kernel e (w^2) 0 t * (w * D.C (I*ν+t*w)))
      (Icc 0 1) :=
    (kernel_cont _ _ _).continuousOn.mul (continuousOn_const.mul
      (hc.continuousOn.comp (f := fun t : ℝ => I*ν+t*w) (by fun_prop) fun t ht => hu (hw t ht)))
  unfold single
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hh.intervalIntegrable_of_Icc zero_le_one)]
  simp

theorem atten_real (he : 0 < e) (t : ℝ) :
    atten e t = Gaussian.φ (t/Real.sqrt e) := by
  unfold atten phase Gaussian.φ
  rw [div_pow,Real.sq_sqrt he.le,ofReal_exp]
  push_cast
  congr 1
  ring

theorem Primitive.main (h : D.Primitive e ν F) (hj : D.JetBound M) (hv : ν ∈ band)
    (he : 0 < e) :
    ‖F (I*ν+1) - F (I*ν+(-4)) - D.P₁ e ν‖ ≤
      2*M*ReturnLaws.Oscillation.mass 1 2*(Real.sqrt e)^3 := by
  have hj' := hj.horizontal hv he
  have hmem (t) (ht : t ∈ Icc (-4:ℝ) 1) := zone_horizontal hv (x := t)
    ⟨ht.1,by linarith [ht.2]⟩
  have hl : (-4:ℝ) ≤ 1 := by norm_num
  have hd (t) (ht : t ∈ uIcc (-4:ℝ) 1) :
      HasDerivAt (fun t : ℝ => F (I*ν+t))
        ((Gaussian.φ (t/Real.sqrt e):ℂ)*D.C (I*ν+t)) t := by
    rw [uIcc_of_le hl] at ht
    simpa only [mul_one,add_sub_cancel_left,atten_real he,one_mul] using h.line
      (a := I*ν) (w := 1) (t := t) (by simpa only [mul_one] using hmem t ht)
  obtain ⟨U,_,hu,_,hc⟩ := hj.1
  have hh : ContinuousOn (fun t : ℝ => (Gaussian.φ (t/Real.sqrt e):ℂ)*D.C (I*ν+t))
      (Icc (-4) 1) :=
    (continuous_ofReal.comp (Gaussian.cont.comp (continuous_id'.div_const _))).continuousOn.mul
      (hc.continuousOn.comp (f := fun t : ℝ => I*ν+t) (by fun_prop) fun t ht => hu (hmem t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hh.intervalIntegrable_of_Icc hl)] at hj'
  simpa using hj'

theorem output_zone (hx : x ∈ Icc (2:ℝ) 4) (ν : ℝ) : I*ν+z ν x ∈ zone := by
  simpa [z] using zone_real (x := x+1) ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem diagonal_norm (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4) :
    ‖z ν x - 1‖ ≤ 7 := by
  rw [z,add_sub_right_comm,add_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hx.1] : 0 ≤ x),abs_of_nonneg hv.1]
  linarith [hx.2,hv.2]

theorem diagonal_decay (he : 0 < e) (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖atten e (I*ν+1+t*(z ν x - 1)-I*ν)‖ ≤ Real.exp (-0.5/e) := by
  rw [atten_norm,Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ he.le
  simp [z]
  have h₁ := pow_le_pow_left₀ (mul_nonneg ht.1 hv.1)
    (mul_le_mul_of_nonneg_left hv.2 ht.1) 2
  have h₂ := pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ 1+t*2)
    (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 ht.1) 1) 2
  nlinarith [ht.1,ht.2]

theorem Primitive.diagonal (h : D.Primitive e ν F) (hj : D.JetBound M) (he : 0 < e)
    (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4) :
    ‖F (I*ν+z ν x) - F (I*ν+1)‖ ≤ Real.exp (-0.5/e) * (7*M) := by
  have ha : I*ν+1 ∈ zone := by simpa using zone_horizontal hv (x := 1) (by constructor <;> norm_num)
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : I*ν+1+t*(z ν x - 1) ∈ zone := by
    simpa only [add_sub_add_left_eq_sub] using zone_path ha (output_zone hx ν) ht
  have hi := norm_increment (f := fun t : ℝ => F (I*ν+1+t*(z ν x - 1)))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    (continuousOn_const (c := Real.exp (-0.5/e) * (7*M))) (fun t ht =>
    ⟨_,(h.line (hh t ht)).hasDerivWithinAt,by
      rw [norm_mul,norm_mul]
      exact mul_le_mul (diagonal_decay he hv hx ht)
        (mul_le_mul (diagonal_norm hv hx) (hj.2.2 _ (hh t ht)).2.1
          (norm_nonneg _) (by norm_num)) (by positivity) (Real.exp_pos _).le⟩)
  simp only [ofReal_one,one_mul,ofReal_zero,zero_mul,add_zero,add_assoc,add_sub_cancel,
    intervalIntegral.integral_const,sub_zero,one_smul] at hi
  exact hi

theorem negative_zone (hv : ν ∈ band) (ht : t ∈ Icc (0:ℝ) 1) :
    I*ν+t*(-4) ∈ zone := by
  simpa using zone_horizontal hv (x := t*(-4)) ⟨by linarith [ht.2],by linarith [ht.1]⟩

def saddleK (M : ℝ) := 2*M*ReturnLaws.Oscillation.mass 1 2 + 7*M

theorem JetBound.single (hj : D.JetBound M) (he : 0 < e) (hv : ν ∈ band)
    (hx : x ∈ Icc (2:ℝ) 4) (hd : Real.exp (-0.5/e) ≤ Real.sqrt e * e) :
    ‖D.single e ν (z ν x) - D.single e ν (-4) - D.P₁ e ν‖ ≤
      saddleK M * (Real.sqrt e * e) := by
  obtain ⟨F,h⟩ := hj.1.primitive hv e
  rw [h.single_eq hj (fun t ht => zone_ray hv ⟨by linarith [hx.1],hx.2⟩ ht),
    h.single_eq hj (fun t ht => negative_zone hv ht),sub_sub_sub_cancel_right]
  have hn := h.diagonal hj he hv hx
  have hm := h.main hj hv he
  rw [show Real.sqrt e ^ 3 = Real.sqrt e * e by
    rw [pow_succ,Real.sq_sqrt he.le,mul_comm]] at hm
  rw [show F (I*ν+z ν x) - F (I*ν+-4) - D.P₁ e ν =
    (F (I*ν+z ν x) - F (I*ν+1)) + (F (I*ν+1) - F (I*ν+-4) - D.P₁ e ν) by abel]
  apply (norm_add_le _ _).trans
  unfold saddleK
  linarith only [hm,hn,mul_le_mul_of_nonneg_right hd (show 0 ≤ 7*M by linarith [hj.2.1])]

end Oscillator
end ReturnLaws
