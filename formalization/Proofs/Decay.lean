module

public import Statement
public import Proofs.Width

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrated exponential losses -/
variable {g h f : ℝ → ℝ} {a b e s t u v z W C : ℝ}

theorem exp_decay (hW : 0 < W) (t : ℝ) :
    (∫ x in 0..t, Real.exp (-(x/W))) ≤ W := by
  rw [intervalIntegral.integral_comp_div (fun y => Real.exp (-y)) hW.ne',
    intervalIntegral.integral_comp_neg Real.exp,integral_exp,zero_div,neg_zero,Real.exp_zero,
    smul_eq_mul,mul_sub,mul_one]
  exact sub_le_self _ (mul_pos hW (Real.exp_pos _)).le

theorem decay_left (hW : 0 < W) (hst : s ≤ t) (cf : ContinuousOn f (Icc s t))
    (h : ∀ x ∈ Icc s t, f x ≤ Real.exp (C - (x-s)/W)) :
    (∫ x in s..t, f x) ≤ Real.exp C * W := by
  calc
    _ ≤ ∫ x in s..t, Real.exp C * Real.exp (-((x-s)/W)) := by
      apply intervalIntegral.integral_mono_on hst (cf.intervalIntegrable_of_Icc hst)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      rw [← Real.exp_add,← sub_eq_add_neg]
      exact h x hx
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun y => Real.exp (-(y/W))),sub_self]
      exact mul_le_mul_of_nonneg_left (exp_decay hW _) (Real.exp_pos _).le

theorem decay_right (hW : 0 < W) (hst : s ≤ t) (cf : ContinuousOn f (Icc s t))
    (h : ∀ x ∈ Icc s t, f x ≤ Real.exp (C - (t-x)/W)) :
    (∫ x in s..t, f x) ≤ Real.exp C * W := by
  calc
    _ ≤ ∫ x in s..t, Real.exp C * Real.exp (-((t-x)/W)) := by
      apply intervalIntegral.integral_mono_on hst (cf.intervalIntegrable_of_Icc hst)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      rw [← Real.exp_add,← sub_eq_add_neg]
      exact h x hx
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun y => Real.exp (-(y/W))),sub_self]
      exact mul_le_mul_of_nonneg_left (exp_decay hW _) (Real.exp_pos _).le

theorem discount_decay (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hW : 0 < W) (hw : width a b e g ≤ W) :
    discount g e t s ≤ Real.exp (1-(t-s)/W) := by
  have nn := div_nonneg (intervalIntegral.integral_nonneg (μ := volume) ht.1
    (fun x hx => hg x (Icc_subset_Icc hs.1 ht.2 hx))) he.le
  have h := (div_le_iff₀ hW).mpr ((width_deficit cg hg he hs ht).trans
    (mul_le_mul_of_nonneg_left hw (add_nonneg nn zero_le_one)))
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith

theorem discount_integral (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hW : 0 < W) (hw : width a b e g ≤ W) :
    (∫ x in s..t, discount g e x s) ≤ Real.exp 1 * W :=
  decay_left hW ht.1 ((discount_cont cg e hs).mono (Icc_subset_Icc hs.1 ht.2))
    (fun _ hx => discount_decay cg hg he hs ⟨hx.1,hx.2.trans ht.2⟩ hW hw)

theorem integral_discount (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hW : 0 < W) (hw : width a b e g ≤ W) :
    (∫ x in s..t, discount g e t x) ≤ Real.exp 1 * W :=
  decay_right hW ht.1 ((discount_rev_cont cg e ⟨hs.1.trans ht.1,ht.2⟩).mono
    (Icc_subset_Icc hs.1 ht.2)) (fun _ hx =>
      discount_decay cg hg he (Icc_subset_Icc hs.1 ht.2 hx) ⟨hx.2,ht.2⟩ hW hw)


def switchLoss (g h : ℝ → ℝ) (s t x : ℝ) :=
  (∫ r in s..x, g r) + (∫ r in x..t, h r)

theorem switch_discount (g h : ℝ → ℝ) (e s t x : ℝ) :
    discount h e t x * discount g e x s = Real.exp (-(switchLoss g h s t x) / e) := by
  unfold discount switchLoss
  rw [← Real.exp_add,← add_div,← neg_add,add_comm]

theorem switch_separation (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (ch : ContinuousOn h (Icc a b)) (hh : ∀ x ∈ Icc a b, 0 ≤ h x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hW : 0 < W) (hw : width a b e (g+h) ≤ W)
    (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (huv : u ≤ v) :
    (v-u)/W ≤ (switchLoss g h s t u + switchLoss g h s t v)/e + 1 := by
  have sub := Icc_subset_Icc hs.1 ht.2
  have ihn := fun x hx => add_nonneg (hg x hx) (hh x hx)
  have nn : 0 ≤ (∫ x in u..v, (g+h) x) / e :=
    div_nonneg (intervalIntegral.integral_nonneg huv (fun x hx =>
      ihn x ⟨(sub hu).1.trans hx.1,hx.2.trans (sub hv).2⟩)) he.le
  have hw' := (width_deficit (cg.add ch) ihn he (sub hu) ⟨huv,(sub hv).2⟩).trans
    (mul_le_mul_of_nonneg_left hw (add_nonneg nn zero_le_one))
  apply ((div_le_iff₀ hW).mpr hw').trans
  gcongr
  simp only [Pi.add_apply,intervalIntegral.integral_add (cII cg (sub hu) (sub hv))
    (cII ch (sub hu) (sub hv)),switchLoss]
  have h1 := integral_subinterval cg hg hs.1 hu.1 huv le_rfl (sub hv).2
  have h2 := integral_subinterval ch hh (sub hu).1 le_rfl huv hv.2 ht.2
  have h3 := intervalIntegral.integral_nonneg (μ := volume) hu.1
    (fun x hx => hg x ⟨hs.1.trans hx.1,hx.2.trans (sub hu).2⟩)
  have h4 := intervalIntegral.integral_nonneg (μ := volume) hv.2
    (fun x hx => hh x ⟨(sub hv).1.trans hx.1,hx.2.trans ht.2⟩)
  linarith

/-- One switch costs a constant times the width for the sum of the two
gaps. The proof centers an exponential majorant at a minimizer of the loss. -/
theorem switch_integral (cg : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (ch : ContinuousOn h (Icc a b)) (hh : ∀ x ∈ Icc a b, 0 ≤ h x)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hW : 0 < W) (hw : width a b e (g+h) ≤ W) :
    (∫ x in s..t, discount h e t x * discount g e x s) ≤ 4 * Real.exp (1/2) * W := by
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  have sub := Icc_subset_Icc hs.1 ht.2
  have c : ContinuousOn (switchLoss g h s t) (Icc s t) :=
    ((prim_cont cg hs).add (prim_rev_cont ch ht')).mono sub
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1) c
  have cf : ContinuousOn (fun x => discount h e t x * discount g e x s) (Icc s t) :=
    ((discount_rev_cont ch e ht').mul (discount_cont cg e hs)).mono sub
  have hc (x : ℝ) (hx : x ∈ Icc s t) : switchLoss g h s t m / e ≤ switchLoss g h s t x / e :=
    div_le_div_of_nonneg_right (hmin hx) he.le
  have sep {u v : ℝ} := switch_separation (u := u) (v := v) cg hg ch hh he hs ht hW hw
  rw [← integral_cut cf (left_mem_Icc.mpr ht.1) hm (right_mem_Icc.mpr ht.1)]
  have eq : 4 * Real.exp (1/2) * W =
      Real.exp (1/2) * (2*W) + Real.exp (1/2) * (2*W) := by ring
  rw [eq]
  apply add_le_add
  · apply decay_right (by positivity) hm.1 (cf.mono (Icc_subset_Icc le_rfl hm.2))
    intro x hx
    have hx' := Icc_subset_Icc le_rfl hm.2 hx
    have hh' := sep hx' hm hx.2
    rw [switch_discount,Real.exp_le_exp,neg_div,mul_comm 2 W,div_mul_eq_div_div]
    rw [add_div] at hh'
    linarith [hc x hx']
  · apply decay_left (by positivity) hm.2 (cf.mono (Icc_subset_Icc hm.1 le_rfl))
    intro x hx
    have hx' := Icc_subset_Icc hm.1 le_rfl hx
    have hh' := sep hm hx' hx.1
    rw [switch_discount,Real.exp_le_exp,neg_div,mul_comm 2 W,div_mul_eq_div_div]
    rw [add_div] at hh'
    linarith [hc x hx']

end ReturnLaws
