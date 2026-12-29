module

public import Statement
public import Proofs.GradeBump

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrated comparison for the scaled tails -/

set_option synthInstance.maxHeartbeats 180000
namespace Action
variable {a b c d u v t x y R A B C L D K η α tol : ℝ} {f g : ℝ → ℝ}

theorem positive_side (hR : 1 ≤ R) (hb : R ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ContinuousOn f (Icc R b))
    (h : ∀ t ∈ Icc R b, |f t| ≤ A/t^2 + B/t) :
    (∫ t in R..b, |f t|) ≤ A/R + B*Real.log b := by
  have hr := zero_lt_one.trans_le hR
  have hp := hr.trans_le hb
  have hx (x) (h : x ∈ Icc R b) : 0 < x := hr.trans_le h.1
  let F := fun x : ℝ => A/x^2 + B/x
  have hd : ContinuousOn F (Icc R b) := (continuousOn_const.div
    (continuousOn_id.pow 2) (fun x hx' => (sq_pos_of_pos (hx _ hx')).ne')).add
      (continuousOn_const.div continuousOn_id (fun x hx' => (hx _ hx').ne'))
  have hi := hd.intervalIntegrable_of_Icc (μ := volume) hb
  have he (x) (hm : x ∈ uIcc R b) :
      HasDerivAt (fun y => -A*y⁻¹ + B*Real.log y) (F x) x := by
    rw [uIcc_of_le hb] at hm
    have ht := (hx _ hm).ne'
    simpa only [F,neg_mul_neg,div_eq_mul_inv] using!
      ((hasDerivAt_inv ht).const_mul (-A)).add ((Real.hasDerivAt_log ht).const_mul B)
  apply (intervalIntegral.integral_mono_on hb (hc.abs.intervalIntegrable_of_Icc hb) hi h).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hi]
  rw [div_eq_mul_inv]
  linarith only [mul_nonneg hA (inv_nonneg.mpr hp.le),mul_nonneg hB (Real.log_nonneg hR)]

theorem negative_side (hR : 1 ≤ R) (ha : a ≤ -R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ContinuousOn f (Icc a (-R)))
    (h : ∀ t ∈ Icc a (-R), |f t| ≤ A/|t|^2 + B/|t|) :
    (∫ t in a..(-R), |f t|) ≤ A/R + B*Real.log (-a) := by
  have he : R ≤ -a := le_neg.mpr ha
  have hl (t) (ht : t ∈ Icc R (-a)) : -t ∈ Icc a (-R) := ⟨le_neg.mp ht.2,neg_le_neg ht.1⟩
  have h' (t) (ht : t ∈ Icc R (-a)) : |f (-t)| ≤ A/t^2 + B/t := by
    simpa only [abs_neg,abs_of_pos ((zero_lt_one.trans_le hR).trans_le ht.1)] using h _ (hl _ ht)
  have hh := positive_side hR he hA hB (f := fun t => f (-t))
    (hc.comp continuousOn_id.neg (fun _ ht => hl _ ht)) h'
  rwa [intervalIntegral.integral_comp_neg (fun t => |f t|),neg_neg] at hh


theorem two_sides (hR : 1 ≤ R) (ha : a ≤ -R) (hb : R ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, R ≤ |t| → |f t| ≤ A/|t|^2 + B/|t|) :
    (∫ t in a..b, |f t|) ≤ (∫ t in -R..R, |f t|) + 2*(A/R) +
        B*(Real.log (-a) + Real.log b) ∧
      |(∫ t in a..b, f t) - (∫ t in -R..R, f t)| ≤ 2*(A/R) +
        B*(Real.log (-a) + Real.log b) := by
  have hr := zero_le_one.trans hR
  have hm := neg_le_self hr
  have h₁ : Icc a (-R) ⊆ Icc a b := Icc_subset_Icc_right (hm.trans hb)
  have h₂ : Icc R b ⊆ Icc a b := Icc_subset_Icc_left (ha.trans hm)
  have hl := negative_side hR ha hA hB (hc.mono h₁) (fun t ht =>
    h t (h₁ ht) ((le_neg.mpr ht.2).trans (neg_le_abs t)))
  have hu := positive_side hR hb hA hB (hc.mono h₂) (fun t ht => by
    simpa only [abs_of_nonneg (hr.trans ht.1)] using h t (h₂ ht) (ht.1.trans (le_abs_self _)))
  have hs {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
      (∫ t in a..b, g t) =
      (∫ t in a..(-R), g t) + (∫ t in -R..R, g t) + (∫ t in R..b, g t) := by
    have hi := (hg.mono h₁).intervalIntegrable_of_Icc (μ := volume) ha
    have hj := (hg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hm
    rw [intervalIntegral.integral_add_adjacent_intervals hi hj,
      intervalIntegral.integral_add_adjacent_intervals (hi.trans hj)
        ((hg.mono h₂).intervalIntegrable_of_Icc hb)]
  constructor
  · rw [hs hc.abs]
    linarith only [hl,hu]
  rw [hs hc,add_right_comm,add_sub_cancel_right]
  exact (abs_add_le _ _).trans ((add_le_add
    ((intervalIntegral.abs_integral_le_integral_abs ha).trans hl)
    ((intervalIntegral.abs_integral_le_integral_abs hb).trans hu)).trans (le_of_eq (by ring)))

end Action
end ReturnLaws
