module

public import Statement
public import Proofs.GradeKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Calculus with finitely many jumps in the normalization -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f g : ℝ → E}

theorem integral_finite_jumps (s : Finset ℝ) (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hi : IntervalIntegrable g volume a b)
    (hd : ∀ x ∈ Ioo a b, x ∉ s → HasDerivAt f (g x) x) :
    (∫ x in a..b, g x) = f b - f a := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun x hx => hd x hx (by simp)) hi
  | @insert r s _ ih =>
    by_cases hr : r ∈ Ioo a b
    · have hl : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2.le
      have hu : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
      have h₁ := hi.mono_set (show uIcc a r ⊆ uIcc a b by
        rw [uIcc_of_le hab,uIcc_of_le hr.1.le]; exact hl)
      have h₂ := hi.mono_set (show uIcc r b ⊆ uIcc a b by
        rw [uIcc_of_le hab,uIcc_of_le hr.2.le]; exact hu)
      rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
        ih hr.1.le (hc.mono hl) h₁ (fun x hx hn => hd x ⟨hx.1,hx.2.trans hr.2⟩
          (by simp [hx.2.ne,hn])),
        ih hr.2.le (hc.mono hu) h₂ (fun x hx hn => hd x ⟨hr.1.trans hx.1,hx.2⟩
          (by simp [hx.1.ne',hn]))]
      abel
    apply ih hab hc hi
    intro x hx hn
    exact hd x hx (by simp [show x ≠ r from fun he => hr (he ▸ hx),hn])
end

section
variable {n : ℕ} {A : ℝ → Op n} {H : Op n} {I : Set ℝ} {x : ℝ}

def colMap (i : Fin n) : Vec n →L[ℝ] Op n :=
  ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n) (coordinate i)

theorem sum_columns (H : Op n) : (∑ i, colMap i (H (axis i))) = H := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  change (∑ i, v i • H (axis i)) = H v
  simpa only [map_sum,map_smul] using (congrArg H (sum_axis v))

theorem deriv_columns (hd : ∀ z, HasDerivWithinAt (fun t => A t z) (H z) I x) :
    HasDerivWithinAt A H I x := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    (colMap i).hasFDerivAt.comp_hasDerivWithinAt x (hd (axis i)))
  simpa only [Function.comp_apply,sum_columns] using! h

end

namespace Graded
variable {g : ℕ} {R C η t : ℝ}

theorem bump_cont (ht : |t| ≠ R) (g : ℕ) (C η : ℝ) :
    ContinuousAt (bump g R C η) t := by
  rcases lt_or_gt_of_ne ht with h|h
  · apply (continuousAt_const (y := C*allowance g η)).congr
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with x hx
    exact (show bump g R C η x = _ from ite_eq_left (le_of_lt hx)).symm
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds h)] with x hx
  exact (show bump g R C η x = _ from ite_eq_right (not_le.mpr hx)).symm

def bumpDiscount (g : ℕ) (R C η s t : ℝ) := Real.exp (-(∫ y in s..t, bump g R C η y)/η)

theorem bump_deriv (ht : |t| ≠ R) (g : ℕ) (C η s : ℝ) :
    HasDerivAt (bumpDiscount g R C η s)
      (-bump g R C η t/η * bumpDiscount g R C η s t) t := by
  have hm : Measurable (bump g R C η) := by
    rw [bump_eq]
    exact measurable_const.indicator measurableSet_Icc
  have h := intervalIntegral.integral_hasDerivAt_right
    (bump_integrable g R C η s t continuous_id)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (bump_cont ht g C η)
  rw [mul_comm]
  exact (h.neg.div_const η).exp

theorem bump_discount_cont {u v : ℝ} (hu : u ≤ v) (g : ℕ) (R C η : ℝ) :
    ContinuousOn (bumpDiscount g R C η u) (Icc u v) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (bump_integrable g R C η u v continuous_id) (left_mem_uIcc)
  rw [uIcc_of_le hu] at h
  exact Real.continuous_exp.comp_continuousOn (h.neg.div_const η)

end Graded
end ReturnLaws

