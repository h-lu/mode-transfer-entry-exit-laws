module

public import Statement
public import Proofs.Excursion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Excursion area and cutting an interval -/
variable {g : ℝ → ℝ} {a b u v s t e x w : ℝ}

def fromLeft (g : ℝ → ℝ) (e a t : ℝ) := ∫ x in a..t, discount g e t x

def toRight (g : ℝ → ℝ) (e b s : ℝ) := ∫ x in s..b, discount g e x s

theorem fromLeft_cont (cg : ContinuousOn g (Icc a b)) (e : ℝ) (ha : a ≤ b) :
    ContinuousOn (fromLeft g e a) (Icc a b) := by
  have eq (x : ℝ) : fromLeft g e a x = Excursion.amp g e a 1 1 x := by
    rw [fromLeft,Excursion.finish_one]
    simp
  exact (Excursion.amp_cont cg e (left_mem_Icc.mpr ha) 1 1).congr (fun _ _ => eq _)

theorem toRight_cont (cg : ContinuousOn g (Icc a b)) (e : ℝ) (ha : a ≤ b) :
    ContinuousOn (toRight g e b) (Icc a b) := by
  have h := cDiscount_triangle e ha cg (continuousOn_const (c := (1:ℝ)))
  simp only [one_mul] at h
  exact h

theorem fromLeft_nonneg (g : ℝ → ℝ) (e : ℝ) (hst : s ≤ t) : 0 ≤ fromLeft g e s t :=
  intervalIntegral.integral_nonneg hst (fun _ _ => (discount_pos _ _ _ _).le)

theorem toRight_nonneg (g : ℝ → ℝ) (e : ℝ) (hst : s ≤ t) : 0 ≤ toRight g e t s :=
  intervalIntegral.integral_nonneg hst (fun _ _ => (discount_pos _ _ _ _).le)

theorem area_right (g : ℝ → ℝ) (e s t : ℝ) :
    area s t e g = ∫ y in s..t, toRight g e t y := rfl

theorem area_left (cg : ContinuousOn g (Icc s t)) (e : ℝ) (hst : s ≤ t) :
    area s t e g = ∫ x in s..t, fromLeft g e s x := by
  have h := discount_triangle e hst cg (continuousOn_const (c := (1:ℝ)))
    (continuousOn_const (c := (1:ℝ)))
  simp only [one_mul,mul_one] at h
  exact h.symm

theorem area_nonneg (g : ℝ → ℝ) (e : ℝ) (hst : s ≤ t) : 0 ≤ area s t e g :=
  intervalIntegral.integral_nonneg hst (fun _ hx => toRight_nonneg _ _ hx.2)

theorem area_cut (cg : ContinuousOn g (Icc a b)) (e : ℝ) (hu : u ∈ Icc a b) :
    area a b e g = area a u e g + fromLeft g e a u * toRight g e b u + area u b e g := by
  have hab := hu.1.trans hu.2
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have c1 := toRight_cont (cg.mono (Icc_subset_Icc le_rfl hu.2)) e hu.1
  have c2 := discount_rev_cont cg e hu
  rw [area_right,← integral_cut (toRight_cont cg e hab) ha hu hb,area_right,area_right]
  congr 1
  rw [fromLeft,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add (c1.intervalIntegrable_of_Icc hu.1)
      ((cII c2 ha hu).mul_const _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hu.1] at hx
  have hx' : x ∈ Icc a b := ⟨hx.1,hx.2.trans hu.2⟩
  dsimp only [toRight]
  rw [← integral_cut (discount_cont cg e hx') hx' hu hb,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [mul_comm,discount_chain cg e (uIcc_subset_Icc hu hb hy) hu hx']

theorem area_mono (cg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc u b) : area u v e g ≤ area a b e g := by
  have cu := cg.mono (Icc_subset_Icc hu.1 le_rfl)
  rw [area_cut cg e hu,area_cut cu e hv]
  have h1 := mul_nonneg (fromLeft_nonneg g e hu.1) (toRight_nonneg g e hu.2)
  have h2 := mul_nonneg (fromLeft_nonneg g e hv.1) (toRight_nonneg g e hv.2)
  linarith [area_nonneg g e hu.1,area_nonneg g e hv.2]

theorem area_cont (cg : ContinuousOn g (Icc a b)) (e : ℝ) (hab : a ≤ b) :
    ContinuousOn (fun t => area a t e g) (Icc a b) :=
  (prim_cont (fromLeft_cont cg e hab) (left_mem_Icc.mpr hab)).congr (fun _ hx =>
    area_left (cg.mono (Icc_subset_Icc le_rfl hx.2)) e hx.1)


theorem discount_lower (he : 0 < e) (hm : (∫ x in s..t, g x) ≤ e) :
    Real.exp (-1) ≤ discount g e t s := by
  rw [discount,Real.exp_le_exp,le_div_iff₀ he]
  linarith

theorem integral_lower_const {F : ℝ → ℝ} {c : ℝ} (hst : s ≤ t)
    (cf : ContinuousOn F (Icc s t)) (h : ∀ x ∈ Icc s t, c ≤ F x) :
    (t-s)*c ≤ ∫ x in s..t, F x := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hst intervalIntegrable_const
    (cf.intervalIntegrable_of_Icc hst) h

theorem integral_upper_const {F : ℝ → ℝ} {c : ℝ} (hst : s ≤ t)
    (cf : ContinuousOn F (Icc s t)) (h : ∀ x ∈ Icc s t, F x ≤ c) :
    (∫ x in s..t, F x) ≤ (t-s)*c := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hst (cf.intervalIntegrable_of_Icc hst)
    intervalIntegrable_const h

theorem toRight_lower (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) (hm : (∫ x in s..t, g x) ≤ e) :
    (t-s) * Real.exp (-1) ≤ toRight g e t s := by
  apply integral_lower_const hst (discount_cont cg e (left_mem_Icc.mpr hst))
  exact fun _ hx => discount_lower he ((integral_subinterval cg hg
    le_rfl le_rfl hx.1 hx.2 le_rfl).trans hm)

theorem fromLeft_lower (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) (hm : (∫ x in s..t, g x) ≤ e) :
    (t-s) * Real.exp (-1) ≤ fromLeft g e s t := by
  apply integral_lower_const hst (discount_rev_cont cg e (right_mem_Icc.mpr hst))
  exact fun _ hx => discount_lower he ((integral_subinterval cg hg
    le_rfl hx.1 hx.2 le_rfl le_rfl).trans hm)

theorem toRight_mono (cg : ContinuousOn g (Icc s t)) (e : ℝ) (hu : u ∈ Icc s t) :
    toRight g e u s ≤ toRight g e t s :=
  integral_subinterval (discount_cont cg e (left_mem_Icc.mpr (hu.1.trans hu.2)))
    (fun _ _ => (discount_pos _ _ _ _).le) le_rfl le_rfl hu.1 hu.2 le_rfl

theorem area_strip (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hu : u ∈ Icc s t) (hw : 0 ≤ w)
    (hm : ∀ x ∈ Icc s u, x+w ≤ t ∧ (∫ y in x..x+w, g y) ≤ e) :
    (u-s) * (w * Real.exp (-1)) ≤ area s t e g := by
  have hab := hu.1.trans hu.2
  have c := toRight_cont cg e hab
  apply le_trans _ (integral_subinterval c (fun _ hx => toRight_nonneg _ _ hx.2)
    le_rfl le_rfl hu.1 hu.2 le_rfl)
  apply integral_lower_const hu.1 (c.mono (Icc_subset_Icc le_rfl hu.2))
  intro x hx
  obtain ⟨hxw,hm'⟩ := hm x hx
  have sub := Icc_subset_Icc hx.1 hxw
  have hxx : x ≤ x+w := le_add_of_nonneg_right hw
  apply le_trans _ (toRight_mono (cg.mono (Icc_subset_Icc hx.1 le_rfl)) e ⟨hxx,hxw⟩)
  simpa only [add_sub_cancel_left] using
    toRight_lower (cg.mono sub) (fun y hy => hg y (sub hy)) he hxx hm'

theorem area_upper (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) (hw : 0 < w) (hW : width s t e g ≤ w) :
    area s t e g ≤ (t-s) * (Real.exp 1 * w) :=
  integral_upper_const hst (toRight_cont cg e hst)
    (fun _ hx => discount_integral cg hg he hx ⟨hx.2,le_rfl⟩ hw hW)


theorem area_quadratic (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) : area s t e g ≤ (t-s)^2/2 := by
  calc
    _ ≤ ∫ y in s..t, t-y := by
      apply intervalIntegral.integral_mono_on hst
        ((toRight_cont cg e hst).intervalIntegrable_of_Icc hst)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      have sub := Icc_subset_Icc hx.1 (le_refl t)
      have h := integral_upper_const hx.2 ((discount_cont cg e hx).mono sub)
        (fun y hy => discount_le_one he hy.1 (fun z hz => hg z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩))
      simpa [toRight] using h
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun y => y) t,integral_id,sub_self]
      ring

theorem area_lower (cg : ContinuousOn g (Icc s t)) (hg : ∀ x ∈ Icc s t, 0 ≤ g x)
    (he : 0 < e) (hst : s ≤ t) (hm : (∫ x in s..t, g x) ≤ e) :
    (t-s)^2 / (2*Real.exp 1) ≤ area s t e g := by
  calc
    _ = ∫ y in s..t, (t-y) * Real.exp (-1) := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun y => y) t,integral_id,sub_self,
        Real.exp_neg,div_mul_eq_div_div]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hst (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((toRight_cont cg e hst).intervalIntegrable_of_Icc hst)
      intro x hx
      have sub := Icc_subset_Icc hx.1 (le_refl t)
      exact toRight_lower (cg.mono sub) (fun y hy => hg y (sub hy)) he hx.2
        ((integral_subinterval cg hg le_rfl hx.1 hx.2 le_rfl le_rfl).trans hm)

theorem width_area (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hab : a ≤ b) : width a b e g ^ 2 / (2*Real.exp 1) ≤ area a b e g := by
  obtain ⟨s,hs,t,ht,eq,hm⟩ := width_attained hab he.le cg
  have sub := Icc_subset_Icc hs.1 ht.2
  rw [eq]
  exact (area_lower (cg.mono sub) (fun y hy => hg y (sub hy)) he ht.1 hm).trans
    (area_mono cg e hs ht)

end ReturnLaws
