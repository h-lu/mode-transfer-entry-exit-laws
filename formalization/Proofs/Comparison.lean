module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar comparisons on a closed interval -/
section
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem anti_of_slope
    (h : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ p ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx =>
    (h x hx).choose_spec.1.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
  · exact fun x hx => ((h x (interior_subset hx)).choose_spec.1.mono interior_subset).differentiableWithinAt
  intro x hx
  obtain ⟨p,hp,hn⟩ := h x (interior_subset hx)
  rwa [(hp.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]

theorem mono_of_slope
    (h : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ 0 ≤ p) :
    MonotoneOn f (Icc a b) := by
  have ha : AntitoneOn (fun t => -f t) (Icc a b) := by
    apply anti_of_slope
    intro x hx
    obtain ⟨p,hp,hn⟩ := h x hx
    exact ⟨_,hp.neg,neg_nonpos.mpr hn⟩
  exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (ha hx hy hxy)

theorem strictAnti_of_slope
    (h : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ p < 0) :
    StrictAntiOn f (Icc a b) := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx =>
    (h x hx).choose_spec.1.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
  intro x hx
  obtain ⟨p,hp,hn⟩ := h x (interior_subset hx)
  rwa [(hp.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]

/-- Exponential comparison in terms of a primitive of the logarithmic rate. -/
theorem exp_compare (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ p q, HasDerivWithinAt f p (Icc a b) x ∧
      HasDerivWithinAt g q (Icc a b) x ∧ p ≤ q * f x) :
    f b ≤ f a * Real.exp (g b - g a) := by
  have H : AntitoneOn (fun t => f t * Real.exp (-g t)) (Icc a b) := by
    apply anti_of_slope
    intro x hx
    obtain ⟨p,q,hp,hq,hpq⟩ := h x hx
    refine ⟨_,hp.fun_mul hq.neg.exp,?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right hpq (Real.exp_pos (-g x)).le]
  have h' := H (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rwa [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (g b)), ← mul_assoc,
    ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]

end

end ReturnLaws
