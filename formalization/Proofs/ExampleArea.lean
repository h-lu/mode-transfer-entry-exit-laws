module

public import Statement
public import Proofs.PowerExample

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Excursion area before the final interval of length H -/

namespace FiniteOrder

variable {e s t M : ℝ} {r : ℕ}

theorem example_int (r : ℕ) (hs : (-1:ℝ) ≤ s) (hst : s ≤ t) (ht : t ≤ 0)
    (hm : -s ≤ M) : (∫ x in s..t, exampleGap r x) ≤ (t-s)*M^r :=
  integral_upper_const hst ((example_cont r).mono (Icc_subset_Icc hs ht))
    (fun _ hx => pow_le_pow_left₀ (neg_nonneg.mpr (hx.2.trans ht))
      ((neg_le_neg hx.1).trans hm) r)

theorem final_interval (r : ℕ) (he : 0 < e) (hh : lengthScale r e ≤ 1) :
    lengthScale r e * Real.exp (-1) ≤ fromLeft (exampleGap r) e (-(lengthScale r e)) 0 := by
  have hp := length_pos r he
  have hs := neg_le_neg hh
  have ht := (neg_neg_of_pos hp).le
  have sub := Icc_subset_Icc hs (le_refl (0:ℝ))
  have il := example_int r hs ht le_rfl (le_refl _)
  rw [neg_neg,zero_sub,neg_neg,mul_comm,length_pow_mul r he] at il
  simpa only [zero_sub,neg_neg] using fromLeft_lower ((example_cont r).mono sub)
    (fun _ hx => example_nn _ _ (sub hx)) he ht il

theorem before_area (r : ℕ) (he : 0 < e) (hh : lengthScale r e ≤ 1/2) :
    (1 / ((2^r)^2 * (2 * Real.exp 1))) * lengthScale r e ^ 2 ≤
      area (-1) (-(lengthScale r e)) e (exampleGap r) := by
  let H := lengthScale r e
  let s := -H - H/2^r
  have hp : 0 < H := length_pos _ he
  have h1 : H/2^r ≤ H := div_le_self hp.le (one_le_pow₀ (by norm_num))
  have h2 : 0 < H/2^r := by positivity
  have hs : -1 ≤ s := by unfold s; change H ≤ 1/2 at hh; linarith
  have hst : s ≤ -H := by unfold s; linarith
  have ht : -H ≤ 0 := by linarith
  have il := example_int r hs hst ht (show -s ≤ 2*H by unfold s; linarith)
  have eq : -H-s = H/2^r := by unfold s; ring
  have hm : (∫ x in s..-H, exampleGap r x) ≤ e := by
    apply il.trans_eq
    rw [eq,mul_pow,← length_pow_mul r he]
    change H/2^r * (2^r * H^r) = _
    field_simp
    exact mul_comm _ _
  have sub := Icc_subset_Icc hs ht
  apply le_trans _ (area_mono ((example_cont r).mono (Icc_subset_Icc le_rfl ht)) e ⟨hs,hst⟩ ⟨hst,le_rfl⟩)
  apply le_trans _ (area_lower ((example_cont r).mono sub)
    (fun _ hx => example_nn _ _ (sub hx)) he hst hm)
  rw [eq,div_pow,div_mul_eq_div_div]
  unfold H
  exact le_of_eq (by ring)


theorem early_duration (he : 0 < e) (hs : s ∈ Icc (-1) (-(2*lengthScale 1 e))) :
    e / (-s) * Real.exp (-1) ≤ toRight (exampleGap 1) e (-(lengthScale 1 e)) s := by
  let H := lengthScale 1 e
  have hp : 0 < H := length_pos _ he
  have h1 : 2*H ≤ -s := by linarith [show s ≤ -(2*H) from hs.2]
  have h2 : 0 < -s := by linarith
  have h3 : 0 < e/(-s) := div_pos he h2
  have h4 : e/(-s) ≤ H := by
    apply (div_le_iff₀ h2).mpr
    have h5 : H^2 = e := length_pow 1 he
    nlinarith
  let v := s+e/(-s)
  have hv : v ≤ -H := by unfold v; linarith
  have hs' : s ≤ v := le_add_of_nonneg_right h3.le
  have ht := (neg_neg_of_pos hp).le
  have cv := (example_cont 1).mono (Icc_subset_Icc hs.1 ht)
  have sub := Icc_subset_Icc hs.1 (hv.trans ht)
  have h6 : (∫ x in s..v, exampleGap 1 x) ≤ e := by
    apply (example_int 1 hs.1 hs' (hv.trans ht) le_rfl).trans_eq
    unfold v
    rw [add_sub_cancel_left,pow_one,div_mul_cancel₀ _ h2.ne']
  apply le_trans _ (toRight_mono cv e ⟨hs',hv⟩)
  simpa only [v,add_sub_cancel_left] using toRight_lower ((example_cont 1).mono sub)
    (fun _ hx => example_nn _ _ (sub hx)) he hs' h6

theorem early_strip (he : 0 < e) (hh : lengthScale 1 e ≤ 1/2) :
    e * ((logScale e / 2) - Real.log 2) * Real.exp (-1) ≤
      area (-1) (-(lengthScale 1 e)) e (exampleGap 1) := by
  let H := lengthScale 1 e
  have hp : 0 < H := length_pos _ he
  have h2 : 2*H ≤ 1 := by change H ≤ 1/2 at hh; linarith
  have hu : -(2*H) ∈ Icc (-1) (-H) := ⟨by linarith,by linarith⟩
  have hv := hu.1.trans hu.2
  have cg := (example_cont 1).mono (Icc_subset_Icc le_rfl (neg_neg_of_pos hp).le)
  have ct := toRight_cont cg e hv
  apply le_trans _ (integral_subinterval ct (fun _ h => toRight_nonneg _ _ h.2)
    le_rfl le_rfl hu.1 hu.2 le_rfl)
  have hh' : ContinuousOn (fun x => e / (-x) * Real.exp (-1)) (Icc (-1) (-(2*H))) :=
    (continuousOn_const.div continuousOn_id.neg (fun x hx => by
      change -x ≠ 0
      linarith [hx.2])).mul continuousOn_const
  apply le_trans _ (intervalIntegral.integral_mono_on hu.1
    (hh'.intervalIntegrable_of_Icc hu.1)
    (cII ct (left_mem_Icc.mpr hv) hu) (fun _ hx => early_duration he hx))
  have hn : 0 ∉ uIcc (2*H) 1 := by
    rw [uIcc_of_le h2]
    exact fun h => (show 0 < 2*H by positivity).not_ge h.1
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_neg (fun x => e/x),
    neg_neg,neg_neg]
  simp_rw [div_eq_mul_inv e, intervalIntegral.integral_const_mul]
  rw [integral_inv hn,Real.log_div one_ne_zero (by positivity),Real.log_one,
    Real.log_mul (by norm_num) hp.ne',show Real.log H = -(logScale e/2) by
      simpa [H,one_add_one_eq_two] using length_log 1 he]
  exact le_of_eq (by ring)


def lowerK (r : ℕ) : ℝ :=
  if r = 1 then Real.exp (-1)/4 else 1 / ((2^r)^2 * (2 * Real.exp 1))

theorem lowerK_pos (r : ℕ) : 0 < lowerK r := by
  unfold lowerK
  split <;> positivity

theorem lower_area (r : ℕ) (he : 0 < e) (hh : lengthScale r e ≤ 1/2)
    (hl : 4 * Real.log 2 ≤ logScale e) :
    lowerK r * (lengthScale r e ^ 2 * logFactor r e) ≤
      area (-1) (-(lengthScale r e)) e (exampleGap r) := by
  by_cases h : r = 1
  · subst r
    rw [lowerK,logFactor,ite_eq_left rfl,ite_eq_left rfl,show lengthScale 1 e ^ 2 = e from length_pow 1 he]
    apply le_trans _ (early_strip he hh)
    have m := mul_le_mul_of_nonneg_left hl (mul_pos he (Real.exp_pos (-1))).le
    linarith
  · rw [lowerK,logFactor,ite_eq_right h,ite_eq_right h,mul_one]
    exact before_area r he hh

end FiniteOrder
end ReturnLaws
