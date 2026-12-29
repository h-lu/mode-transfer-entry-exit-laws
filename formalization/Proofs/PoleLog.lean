module

public import Statement
public import Proofs.PoleCompatibility

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A logarithmic primitive on the upper branch, with a variable normalizing factor -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

open Complex
variable {l q : ℝ → ℂ}

def primitive (g : Fin k → ℂ) (R : ℂ) : ℂ :=
  (∑ i, (xi i:ℂ) * Complex.log (-I * g i)) - Complex.log R / 2

def logWeight (g : Fin k → ℂ) : ℝ :=
  (∑ i, xi i * Real.log ‖g i‖) - Real.log ‖res g‖ / 2

theorem slit_upper (hi : 0 ≤ z.im) (hz : z ≠ 0) : -I*z ∈ slitPlane := by
  rw [mem_slitPlane_iff,neg_mul,neg_re,I_mul_re,neg_neg,neg_im,I_mul_im]
  rcases hi.eq_or_lt with he|hp
  · exact Or.inr (neg_ne_zero.mpr (fun h => hz (Complex.ext h he.symm)))
  exact Or.inl hp

theorem log_deriv (hq : HasDerivAt q w t) (hp : q t ∈ slitPlane) :
    HasDerivAt (fun s => Complex.log (q s)) (w / q t) t := by
  rw [div_eq_mul_inv]
  exact (Complex.hasDerivAt_log hp).scomp t hq

theorem res_deriv (hl : HasDerivAt l w t) (hg : ∀ i, gap d (l t) t i ≠ 0)
    (hs : res (gap d (l t) t) ≠ 0) :
    HasDerivAt (fun s => res (gap d (l s) s))
      (-(∑ i, mass (gap d (l t) t) i * change d (l t) w t i) * res (gap d (l t) t)) t := by
  rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  apply HasDerivAt.fun_sum
  intro i _
  apply ((gap_deriv (d := d) hl i).inv (hg i)).congr_deriv
  unfold mass change
  field_simp [hg i]

theorem primitive_deriv (hl : HasDerivAt l w t) (hq : HasDerivAt q v t)
    (hg : ∀ i, -I*gap d (l t) t i ∈ slitPlane) (hs : res (gap d (l t) t) ≠ 0)
    (hn : q t ≠ 0) (hp : -res (gap d (l t) t) / q t ∈ slitPlane) :
    HasDerivAt (fun s => primitive (gap d (l s) s) (-res (gap d (l s) s)/q s))
      (rate (gap d (l t) t) (change d (l t) w t) + v/(2*q t)) t := by
  have hz (i) := right_ne_zero_of_mul (slitPlane_ne_zero (hg i))
  have hd : HasDerivAt (fun s => ∑ i, (xi i:ℂ) * Complex.log (-I*gap d (l s) s i))
      (∑ i, (xi i:ℂ)*change d (l t) w t i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    apply (log_deriv ((gap_deriv (d := d) hl i).const_mul (-I)) (hg i)).congr_deriv
    exact mul_div_mul_left _ _ (neg_ne_zero.mpr I_ne_zero)
  have he := (log_deriv ((res_deriv hl hz hs).neg.div hq hn) hp).div_const 2
  apply (hd.sub he).congr_deriv
  simp only [rate,Pi.div_apply,Pi.neg_apply]
  field_simp
  ring


theorem log_reference (g : Fin k → ℂ) :
    (primitive g (-res g/(-I))).re = logWeight g := by
  simp [primitive,logWeight,Complex.re_sum,log_re,Complex.div_ofNat_re]

theorem weight_deriv (hl : HasDerivAt l w t) (hi : (l t).im = 0)
    (hg : ∀ i, gap d (l t) t i ≠ 0) (hs : res (gap d (l t) t) ≠ 0) :
    HasDerivAt (fun s => logWeight (gap d (l s) s))
      (rate (gap d (l t) t) (change d (l t) w t)).re t := by
  have hz (i) : (gap d (l t) t i).im = 0 := by simp [gap,hi]
  have hr : (res (gap d (l t) t)).im = 0 := by
    simp [res,Complex.im_sum,inv_im,hz]
  have hp : -res (gap d (l t) t)/(-I) ∈ slitPlane := by
    rw [show -res (gap d (l t) t)/(-I) = -I * res (gap d (l t) t) by simp [mul_comm]]
    exact slit_upper hr.ge hs
  have hd := primitive_deriv hl (hasDerivAt_const t (-I))
    (fun i => slit_upper (hz i).ge (hg i)) hs (neg_ne_zero.mpr I_ne_zero) hp
  simpa only [Function.comp_def,reCLM_apply,log_reference,zero_div,add_zero] using!
    reCLM.hasFDerivAt.comp_hasDerivAt t hd

end Pole
end ReturnLaws
