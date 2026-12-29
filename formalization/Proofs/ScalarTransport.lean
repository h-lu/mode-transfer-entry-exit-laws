module

public import Statement
public import Proofs.VariableStable
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar comparison using two-sided control of the transport integral -/

namespace Graded
open Lyapunov

variable {a b s t e K M : ℝ} {w f U : ℝ → ℝ}

theorem signed_increment (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hu : ContinuousOn U (Icc a b))
    (hf : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ |p| ≤ U x) :
    |f t-f s| ≤ ∫ x in s..t, U x := by
  let H x := ∫ y in s..x, U y
  have hh (x) (hx : x ∈ Icc a b) : HasDerivWithinAt H (U x) (Icc a b) x :=
    Volterra.primitive hu hs hx
  have h₁ : AntitoneOn (fun x => f x-H x) (Icc a b) := by
    apply anti_of_slope
    intro x hx
    obtain ⟨p,hp,he⟩ := hf x hx
    exact ⟨_,hp.fun_sub (hh x hx),sub_nonpos.mpr (abs_le.mp he).2⟩
  have h₂ : MonotoneOn (fun x => f x+H x) (Icc a b) := by
    apply mono_of_slope
    intro x hx
    obtain ⟨p,hp,he⟩ := hf x hx
    exact ⟨_,hp.fun_add (hh x hx),neg_le_iff_add_nonneg.mp (abs_le.mp he).1⟩
  have hz : H s = 0 := intervalIntegral.integral_same
  change |f t-f s| ≤ H t
  rw [abs_le]
  constructor <;> linarith only [h₁ hs ht hst,h₂ hs ht hst,hz]

theorem scalar_transport (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hw : ContinuousOn w (Icc a b))
    (hK : ∀ x ∈ Icc a b, |∫ y in x..t, w y| ≤ K)
    (hu : ContinuousOn U (Icc a b))
    (hf : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ |p-w x*f x| ≤ U x) :
    |f t-Real.exp (∫ x in s..t, w x)*f s| ≤ Real.exp K * ∫ x in s..t, U x := by
  let H x := -(∫ y in t..x, w y)
  let F x := Real.exp (H x) * f x
  have hh (x) (hx : x ∈ Icc a b) : HasDerivWithinAt H (-w x) (Icc a b) x :=
    (Volterra.primitive hw ht hx).neg
  have hi (x) : H x = ∫ y in x..t, w y := (intervalIntegral.integral_symm t x).symm
  have hd (x) (hx : x ∈ Icc a b) : ∃ p, HasDerivWithinAt F p (Icc a b) x ∧
      |p| ≤ Real.exp K * U x := by
    obtain ⟨p,hp,he⟩ := hf x hx
    refine ⟨_,(hh x hx).exp.fun_mul hp,?_⟩
    rw [show Real.exp (H x) * -w x * f x + Real.exp (H x)*p =
      Real.exp (H x) * (p-w x*f x) by ring,abs_mul,abs_of_pos (Real.exp_pos _),hi]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hK x hx)))
      he (abs_nonneg _) (Real.exp_pos _).le
  have he := signed_increment hs ht hst (hu.const_mul (Real.exp K)) hd
  simpa only [F,hi,intervalIntegral.integral_same,Real.exp_zero,one_mul,
    intervalIntegral.integral_const_mul] using he

theorem trail_integral (he : 0 < e) (hk : 0 < K) (s t : ℝ) :
    (∫ x in s..t, trail K e s x) ≤ e / decay K := by
  have hδ := decay_pos hk
  have hh (x) : HasDerivAt (fun y => -(e/decay K)*trail K e s y) (trail K e s x) x := by
    apply ((trail_deriv K e s x).const_mul (-(e/decay K))).congr_deriv
    field_simp
  have hc : Continuous (trail K e s) := continuous_iff_continuousAt.mpr fun x =>
    (trail_deriv K e s x).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
    (hc.intervalIntegrable s t),show trail K e s s = 1 by simp [trail]]
  linarith only [mul_pos (div_pos he hδ) (trail_pos K e s t)]

theorem trail_far (he : 0 < e) (hk : 0 < K) (hst : 1 ≤ t-s) :
    trail K e s t ≤ e/decay K := by
  have hδ := decay_pos hk
  rw [trail,neg_mul,neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (decay K*(t-s)/e)
  field_simp at h ⊢
  linarith only [h,
    mul_le_mul_of_nonneg_left hst hδ.le,he]

end Graded
end ReturnLaws
