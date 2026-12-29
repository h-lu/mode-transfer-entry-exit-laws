module

public import Statement
public import Proofs.ContactBands

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Quantitative inversion on an interval with a derivative gap -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {f : ℝ → ℝ} {r β : ℝ}

theorem inverse_lower (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc a b, β ≤ |deriv f x|) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    β * |s-t| ≤ |f s-f t| := by
  have hm (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      β * |y-x| ≤ |f y-f x| := by
    have hsub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨u,hu,hu'⟩ := exists_deriv_eq_slope f hxy
      (fun _ h => (hd _ (hsub h)).continuousAt.continuousWithinAt)
      (fun _ h => (hd _ (hsub (Ioo_subset_Icc_self h))).differentiableWithinAt)
    have hh := hb _ (hsub (Ioo_subset_Icc_self hu))
    rw [hu',abs_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne'))] at hh
    exact hh
  rcases lt_trichotomy t s with h|h|h
  · exact hm _ _ ht hs h
  · simp [h]
  rw [abs_sub_comm,abs_sub_comm (f s)]
  exact hm _ _ hs ht h

theorem inverse_zero (hr : 0 < r) (hβ : 0 < β)
    (hd : ∀ x ∈ Icc (z-r) (z+r), DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc (z-r) (z+r), β ≤ |deriv f x|)
    (hz : 2*|f z| < β*r) :
    ∃ x, f x = 0 ∧ |x-z| < r ∧ β*|x-z| ≤ |f z| ∧
      ∀ y, f y = 0 → |y-z| < r → y = x := by
  have hc : z ∈ Icc (z-r) (z+r) := ⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨z,hc⟩
    (show ContinuousOn (f ^ 2) (Icc (z-r) (z+r)) from
      (show ContinuousOn f _ from fun _ h => (hd _ h).continuousAt.continuousWithinAt).pow 2)
  have h₀ : |f x| ≤ |f z| := sq_le_sq.mp (hm hc)
  have hx' := inverse_lower hd hb hx hc
  have hi : |x-z| < r := by
    apply (mul_lt_mul_iff_right₀ hβ).mp
    exact hx'.trans_lt ((abs_sub _ _).trans_lt (by linarith))
  have hi' := abs_lt.mp hi
  have hh := (hm.isLocalMin (Icc_mem_nhds (by linarith only [hi'.1])
    (by linarith only [hi'.2]))).deriv_eq_zero
  rw [((hd x hx).hasDerivAt.pow 2).deriv] at hh
  have hne := abs_pos.mp (hβ.trans_le (hb x hx))
  have hz' : f x = 0 := by simpa [hne] using hh
  rw [hz',zero_sub,abs_neg] at hx'
  refine ⟨x,hz',hi,hx',?_⟩
  intro y hy hy'
  have hy₀ := abs_lt.mp hy'
  have hi₀ := inverse_lower hd hb
    (show y ∈ Icc (z-r) (z+r) from ⟨by linarith only [hy₀.1],by linarith only [hy₀.2]⟩) hx
  rw [hy,hz',sub_zero,abs_zero] at hi₀
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hi₀ hβ) (abs_nonneg _)))


theorem jetPoly_cd (P : Contact d) (n : ℕ) (δ e x : ℝ) (m : ℕ∞ω) :
    ContDiffAt ℝ m (P.jetPoly n δ e) x :=
  (show ContDiffAt ℝ m (fun t : ℝ => P.α n*t^n) x by fun_prop).add (lower_cd _ _ _ _)

theorem slope_bound (P : Contact d) (n : ℕ) (δ L : ℝ) :
    ∃ D > 0, ∀ e > 0, 0 < P.radius n δ e → ∀ z ∈ Icc (-L) L,
      ∀ x ∈ Icc (-L) L, |deriv (P.jetPoly n δ e) x - deriv (P.jetPoly n δ e) z| ≤ D*|x-z| := by
  let b (i : ℕ) := (i.descFactorial 2 : ℝ) * L^(i-2)
  let D := |P.α n| * b n + ∑ i ∈ Finset.range n, b i
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro e he hR z hz x hx
  have hstep (u : ℝ) (_ : u ∈ Icc (-L) L) :
      HasDerivWithinAt (deriv (P.jetPoly n δ e)) (iteratedDeriv 2 (P.jetPoly n δ e) u)
        (Icc (-L) L) u := by
    rw [← iteratedDeriv_one]
    exact (jet_step (n := 2) (P.jetPoly_cd n δ e u _) (show 1 < 2 by decide)).hasDerivWithinAt
  have hbound (u : ℝ) (hu : u ∈ Icc (-L) L) :
      ‖iteratedDeriv 2 (P.jetPoly n δ e) u‖ ≤ max 1 D := by
    have hp (i : ℕ) : |(i.descFactorial 2 : ℝ) * u^(i-2)| ≤ b i := by
      rw [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u)
        (abs_le.mpr hu) _) (Nat.cast_nonneg _)
    apply le_trans _ (le_max_right _ _)
    rw [Real.norm_eq_abs,show P.jetPoly n δ e =
        fun t => P.α n*t^n + lower n (P.coef n δ e) t from rfl,
      iteratedDeriv_fun_add (by fun_prop) (lower_cd _ _ _ _),iteratedDeriv_const_mul_field,
      iteratedDeriv_pow,lower_iter]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (P.coef_le he hR (Finset.mem_range.mp hi))).trans (hp _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := iteratedDeriv 2 (P.jetPoly n δ e)) hstep hbound hz hx

end Contact
end ReturnLaws

