module

public import Statement
public import Proofs.ExcursionPairs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Splitting the area without independent choices of excursions

The square of either endpoint integral is at most twice the area. At a
cut with equal areas on both sides the contribution across the cut is
therefore at most twice either side. Each side retains at least a quarter. -/

variable {g f : ℝ → ℝ} {a b s t u e : ℝ}

theorem triangle_square (cf : ContinuousOn f (Icc s t)) (hst : s ≤ t) :
    (∫ x in s..t, f x)^2 = 2 * ∫ x in s..t, f x * ∫ y in s..x, f y := by
  have ha := left_mem_Icc.mpr hst
  have hb := right_mem_Icc.mpr hst
  have c := cf.mul (prim_cont cf ha)
  have d := (prim_rev_cont cf hb).mul cf
  rw [two_mul]
  conv => rhs; rhs; rw [triangle_swap hst cf cf]
  rw [← intervalIntegral.integral_add
    (show IntervalIntegrable (fun x => f x * ∫ y in s..x, f y) volume s t from
      c.intervalIntegrable_of_Icc hst)
    (show IntervalIntegrable (fun x => (∫ y in x..t, f y) * f x) volume s t from
      d.intervalIntegrable_of_Icc hst)]
  rw [sq,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [mul_comm _ (f x),← mul_add,integral_cut cf ha (uIcc_subset_Icc ha hb hx) hb]

theorem triangle_area (cf : ContinuousOn f (Icc s t)) (cg : ContinuousOn g (Icc s t))
    (e : ℝ) (hst : s ≤ t) (hle : ∀ y ∈ Icc s t, ∀ x ∈ Icc y t, f y * f x ≤ discount g e x y) :
    (∫ x in s..t, f x)^2 ≤ 2 * area s t e g := by
  rw [triangle_square cf hst,area_left cg e hst]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ha := left_mem_Icc.mpr hst
  apply intervalIntegral.integral_mono_on hst
    ((cf.mul (prim_cont cf ha)).intervalIntegrable_of_Icc hst)
    ((fromLeft_cont cg e hst).intervalIntegrable_of_Icc hst)
  intro x hx
  dsimp only [Pi.mul_apply,fromLeft]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hx.1 ((cII cf ha hx).const_mul _)
    (cII (discount_rev_cont cg e hx) ha hx)
  intro y hy
  rw [mul_comm]
  exact hle y ⟨hy.1,hy.2.trans hx.2⟩ x ⟨hy.2,hx.2⟩

theorem fromLeft_sq (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) : fromLeft g e s t ^2 ≤ 2 * area s t e g := by
  have ht := right_mem_Icc.mpr hst
  apply triangle_area (discount_rev_cont cg e ht) cg e hst
  intro y hy x hx
  have hx' : x ∈ Icc s t := ⟨hy.1.trans hx.1,hx.2⟩
  have dl := discount_le_one he hx.2 (fun z hz => hg z ⟨hx'.1.trans hz.1,hz.2⟩)
  rw [discount_product cg e hx' ht hy]
  apply (mul_le_of_le_one_right (mul_nonneg (discount_pos _ _ _ _).le (discount_pos _ _ _ _).le) dl).trans
  exact mul_le_of_le_one_left (discount_pos _ _ _ _).le dl

theorem toRight_sq (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) : toRight g e t s ^2 ≤ 2 * area s t e g := by
  have hs := left_mem_Icc.mpr hst
  apply triangle_area (discount_cont cg e hs) cg e hst
  intro y hy x hx
  have hx' : x ∈ Icc s t := ⟨hy.1.trans hx.1,hx.2⟩
  have dl := discount_le_one he hy.1 (fun z hz => hg z ⟨hz.1,hz.2.trans hy.2⟩)
  rw [discount_product cg e hy hx' hs]
  apply (mul_le_of_le_one_left (mul_nonneg (discount_pos _ _ _ _).le (discount_pos _ _ _ _).le) dl).trans
  exact mul_le_of_le_one_right (discount_pos _ _ _ _).le dl


theorem area_rev_cont (cg : ContinuousOn g (Icc a b)) (e : ℝ) (hab : a ≤ b) :
    ContinuousOn (fun s => area s b e g) (Icc a b) :=
  prim_rev_cont (toRight_cont cg e hab) (right_mem_Icc.mpr hab)

@[simp] theorem area_self (g : ℝ → ℝ) (e t : ℝ) : area t t e g = 0 := by simp [area]

theorem area_subadd (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hu : u ∈ Icc a b) :
    area a b e g ≤ 2 * (area a u e g + area u b e g) := by
  have hl := Icc_subset_Icc (le_refl a) hu.2
  have hr := Icc_subset_Icc hu.1 (le_refl b)
  rw [area_cut cg e hu]
  nlinarith only [fromLeft_sq (cg.mono hl) (fun x hx => hg x (hl hx)) he hu.1,
    toRight_sq (cg.mono hr) (fun x hx => hg x (hr hx)) he hu.2,
    sq_nonneg (fromLeft g e a u - toRight g e b u)]

theorem area_balance (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hab : a ≤ b) :
    ∃ u ∈ Icc a b, area a b e g / 4 ≤ area a u e g ∧ area a b e g / 4 ≤ area u b e g := by
  have h := intermediate_value_Icc hab ((area_cont cg e hab).sub (area_rev_cont cg e hab))
  have nn := area_nonneg g e hab
  obtain ⟨u,hu,eq⟩ := h (show 0 ∈ _ by simpa using And.intro nn nn)
  dsimp only [Pi.sub_apply] at eq
  have hs := area_subadd cg hg he hu
  exact ⟨u,hu,by linarith,by linarith⟩

end ReturnLaws
