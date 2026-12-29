module

public import Statement
public import Proofs.Decay
public import Proofs.Cost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Reversing two consecutive scalar integrations -/

variable {g f h : ℝ → ℝ} {a b s t e : ℝ}

theorem triangle_swap (hst : s ≤ t) (cf : ContinuousOn f (Icc s t))
    (ch : ContinuousOn h (Icc s t)) :
    (∫ x in s..t, f x * ∫ y in s..x, h y) =
      ∫ y in s..t, (∫ x in y..t, f x) * h y := by
  let u := fun x => ∫ y in s..x, h y
  let v := fun x => ∫ y in t..x, f y
  have hu (x : ℝ) (hx : x ∈ uIcc s t) : HasDerivWithinAt u (h x) (uIcc s t) x := by
    rw [uIcc_of_le hst] at hx ⊢
    exact Volterra.primitive ch (left_mem_Icc.mpr hst) hx
  have hv (x : ℝ) (hx : x ∈ uIcc s t) : HasDerivWithinAt v (f x) (uIcc s t) x := by
    rw [uIcc_of_le hst] at hx ⊢
    exact Volterra.primitive cf (right_mem_Icc.mpr hst) hx
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
    (ch.intervalIntegrable_of_Icc hst) (cf.intervalIntegrable_of_Icc hst)
  calc
    _ = ∫ x in s..t, u x * f x :=
      intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)
    _ = -∫ x in s..t, h x * v x := by
      rw [ibp,show v t = 0 by simp [v],show u s = 0 by simp [u],mul_zero,zero_mul,sub_zero,zero_sub]
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [v]
      rw [mul_comm,← neg_mul,← intervalIntegral.integral_symm]

theorem discount_triangle (e : ℝ) (hst : s ≤ t)
    (cg : ContinuousOn g (Icc s t)) (cf : ContinuousOn f (Icc s t))
    (ch : ContinuousOn h (Icc s t)) :
    (∫ x in s..t, f x * ∫ y in s..x, discount g e x y * h y) =
      ∫ y in s..t, (∫ x in y..t, f x * discount g e x y) * h y := by
  have hs := left_mem_Icc.mpr hst
  have eq := triangle_swap hst (cf.mul (discount_cont cg e hs))
    ((discount_rev_cont cg e hs).mul ch)
  refine Eq.trans ?_ (eq.trans ?_)
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hst] at hx
    dsimp only [Pi.mul_apply]
    rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [← mul_assoc,discount_chain cg e hx hs (uIcc_subset_Icc hs hx hy)]
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hst] at hy
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc,← intervalIntegral.integral_mul_const]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [mul_assoc,discount_chain cg e (uIcc_subset_Icc hy (right_mem_Icc.mpr hst) hx) hs hy]

theorem cDiscount_triangle (e : ℝ) (hst : s ≤ t)
    (cg : ContinuousOn g (Icc s t)) (cf : ContinuousOn f (Icc s t)) :
    ContinuousOn (fun y => ∫ x in y..t, f x * discount g e x y) (Icc s t) := by
  have hs := left_mem_Icc.mpr hst
  have ci := prim_rev_cont (cf.mul (discount_cont cg e hs)) (right_mem_Icc.mpr hst)
  apply (ci.mul (discount_rev_cont cg e hs)).congr
  intro y hy
  dsimp only [Pi.mul_apply]
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [mul_assoc,discount_chain cg e (uIcc_subset_Icc hy (right_mem_Icc.mpr hst) hx) hs hy]

theorem discount_triangle_bound (e : ℝ) (hst : s ≤ t)
    (cg : ContinuousOn g (Icc s t)) (cf : ContinuousOn f (Icc s t))
    (ch : ContinuousOn h (Icc s t)) (hh : ∀ x ∈ Icc s t, 0 ≤ h x) {A : ℝ}
    (ha : ∀ y ∈ Icc s t, (∫ x in y..t, f x * discount g e x y) ≤ A) :
    (∫ x in s..t, f x * ∫ y in s..x, discount g e x y * h y) ≤ A * ∫ y in s..t, h y := by
  rw [discount_triangle e hst cg cf ch,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hst
    (((cDiscount_triangle e hst cg cf).mul ch).intervalIntegrable_of_Icc hst)
    ((continuousOn_const.mul ch).intervalIntegrable_of_Icc hst)
    (fun y hy => mul_le_mul_of_nonneg_right (ha y hy) (hh y hy))

end ReturnLaws
