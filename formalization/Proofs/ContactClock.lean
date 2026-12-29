module

public import Statement
public import Proofs.ContactThreshold

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Reciprocal speed on the full closed interval and uniqueness of the clock -/

open Moving
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

def XLip (P : Contact d) (n : ℕ) (T C : ℝ) :=
  ∀ z ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |P.X n z - P.X n t| ≤ C*|z-t|

theorem Coordinate.lip (ht : P.Coordinate n T (P.X n)) :
    ∃ C ≥ 1, P.XLip n T C := by
  have hd : ContinuousOn (deriv (P.X n)) (Icc (-T) T) := fun x hx =>
    (cd_deriv (m := 0) (ht.1.at_point hx) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro z hz t ht'
  simpa only [Real.norm_eq_abs] using (convex_Icc (-T) T).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ht.1.at_point hx).differentiableAt (by simp))
    (fun x hx => (hC _ hx).trans (le_max_right 1 C)) ht' hz

theorem Coordinate.in_span (ht : P.Coordinate n T (P.X n)) (hz : z ∈ Icc (-T) T) :
    P.X n z ∈ Icc P.u (P.X n T) :=
  ⟨(ht.mem hz).1.le, ht.2.2.2.1.monotoneOn hz
    (right_mem_Icc.mpr (hz.1.trans hz.2)) hz.2⟩

theorem Coordinate.clock (ht : P.Coordinate n T (P.X n)) (he : 0 < e)
    (hx : t ∈ Icc (-T) T) (hl : P.XLip n T K) (hK : K ≤ C) :
    P.Clock n T e t C := by
  unfold Clock
  intro X I k hk hp start time
  have hu : P.u ∈ I := left_mem_Icc.mpr
    ((ht.in_span hx).1.trans (ht.in_span hx).2)
  have hd : ∀ x ∈ I, HasDerivWithinAt time (k x/e) I x := fun x h =>
    ((Volterra.primitive hk hu h).div_const e).const_add start
  have h₀ : time P.u = start := by simp [time]
  refine ⟨h₀,hd,?_,?_⟩
  · intro W _ hw
    have hdiff : ∀ x ∈ I, HasDerivWithinAt (fun y => W y - time y) 0 I x := by
      intro x h
      have H := (hw x h).sub (hd x h)
      rw [sub_self] at H
      exact H
    have hh : W (X t) - time (X t) = W P.u - time P.u :=
      equation_const hdiff (ht.in_span hx) hu
    rw [h₀] at hh
    unfold time at hh
    linarith
  intro M hM hm z hz
  have hh : |X z - X t| ≤ C * |z-t| := (hl _ hz _ hx).trans
    (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
  have hd' (x) (h : x ∈ I) : ‖k x/e‖ ≤ M/e := by
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (hp _ h) he)]
    exact div_le_div_of_nonneg_right (hm _ h) he.le
  have h := (convex_Icc P.u (X T)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => k x / e) hd hd' (ht.in_span hx) (ht.in_span hz)
  simp only [Real.norm_eq_abs] at h
  refine ⟨hh,h.trans ((mul_le_mul_of_nonneg_left hh (div_pos hM he).le).trans_eq ?_)⟩
  ring

theorem Observed.direction (h : P.Observed n δ T e M) (ht : P.Touch n δ T e t) :
    P.Y e (P.X n t) = δ • P.unit e (P.X n t) := by
  rw [unit,(h.eq ht.1).mp ht.2.1,smul_smul,mul_inv_cancel₀ h.radius.ne',one_smul]

end Contact
end ReturnLaws

