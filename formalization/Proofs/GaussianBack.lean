module

public import Statement
public import Proofs.GaussianCut

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A Gaussian excursion returning to its initial state

The primitive retains the finite lower cut. Its logarithmic part is
concentrated near the first crossing. -/

namespace Gaussian
variable {a b c x y z h : ℝ}

def segment (a x : ℝ) := G x - G a
def ratio (a x : ℝ) := segment a x / φ x
def back (a x : ℝ) := φ x * ∫ y in a..x, ratio a y

theorem segment_int (a x : ℝ) : segment a x = ∫ t in a..x, φ t := G_sub _ _
theorem csegment (a : ℝ) : Continuous (segment a) := G_cont.sub continuous_const
theorem segment_deriv (a x : ℝ) : HasDerivAt (segment a) (φ x) x :=
  (G_deriv _).sub_const _
theorem segment_bound (a x : ℝ) : segment a x ≤ N :=
  (sub_le_self _ (G_pos _)).trans (G_le _)
theorem segment_nonneg (h : a ≤ x) : 0 ≤ segment a x := sub_nonneg.mpr (G_mono h)
theorem cratio (a : ℝ) : Continuous (ratio a) :=
  (csegment a).div cont (fun x => (pos x).ne')
theorem ratio_nonneg (h : a ≤ x) : 0 ≤ ratio a x :=
  div_nonneg (segment_nonneg h) (pos _).le
theorem back_nonneg (h : a ≤ x) : 0 ≤ back a x :=
  mul_nonneg (pos _).le (intervalIntegral.integral_nonneg h fun _ ht => ratio_nonneg ht.1)

@[simp] theorem segment_self (a : ℝ) : segment a a = 0 := sub_self _
@[simp] theorem back_self (a : ℝ) : back a a = 0 := by simp [back]

theorem back_deriv (a x : ℝ) : HasDerivAt (back a) (segment a x - x * back a x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    ((cratio a).intervalIntegrable a x) (cratio a).aestronglyMeasurable.stronglyMeasurableAtFilter
    (cratio a).continuousAt
  convert (deriv x).fun_mul h using 1
  · rfl
  rw [back,ratio,mul_div_cancel₀ _ (pos x).ne']
  ring

theorem cback (a : ℝ) : Continuous (back a) :=
  continuous_iff_continuousAt.mpr fun x => (back_deriv a x).continuousAt

def tailK := 2 * (1 + N * Real.exp 1)

theorem tailK_pos : 0 < tailK := by
  have := N_pos
  unfold tailK
  positivity

theorem ratio_neg (a : ℝ) (hx : x ≤ 0) : ratio a x ≤ tailK / (1-x) := by
  have hp := pos x
  have ha : ratio a x ≤ G x / φ x :=
    div_le_div_of_nonneg_right (sub_le_self _ (G_pos _)) hp.le
  apply ha.trans
  have hh := N_pos
  have hn : 0 < 1-x := by linarith
  rcases le_total x (-1) with h|h
  · have hx' : 0 < -x := by linarith
    have hg := (mills hx').1
    rw [← G_neg,neg_neg,neg] at hg
    apply (div_le_div_of_nonneg_right hg hp.le).trans
    rw [div_right_comm,div_self hp.ne',div_le_div_iff₀ hx' hn,one_mul]
    have hk : 2 ≤ tailK := by
      unfold tailK
      linarith [mul_pos hh (Real.exp_pos 1)]
    linarith only [mul_le_mul_of_nonneg_right hk hx'.le,h]
  have hφ : 1 ≤ Real.exp 1 * φ x := by
    rw [φ,← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  rw [div_le_div_iff₀ hp hn]
  have hc := mul_le_mul (G_le x) (show 1-x ≤ 2 by linarith) hn.le hh.le
  unfold tailK
  linarith only [hc,mul_le_mul_of_nonneg_left hφ hh.le,hp]

def history (a : ℝ) := tailK * Real.log (1-a)

theorem history_nonneg (ha : a ≤ 0) : 0 ≤ history a :=
  mul_nonneg tailK_pos.le (Real.log_nonneg (by linarith))

theorem history_bound (ha : a ≤ x) (hx : x ≤ 0) :
    (∫ y in a..x, ratio a y) ≤ history a := by
  have hv (y : ℝ) (hy : y ∈ Icc a x) : 0 < 1-y := by linarith [hy.2]
  have hc : ContinuousOn (fun y => tailK / (1-y)) (Icc a x) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun y hy => (hv y hy).ne')
  have hd (y : ℝ) (hy : y ∈ uIcc a x) :
      HasDerivAt (fun y => -tailK * Real.log (1-y)) (tailK / (1-y)) y := by
    rw [uIcc_of_le ha] at hy
    convert (((hasDerivAt_id' y).const_sub 1).log (hv y hy).ne').const_mul (-tailK) using 1
    ring
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) ha
  apply (intervalIntegral.integral_mono_on ha ((cratio a).intervalIntegrable _ _) hi
    (fun _ hy => ratio_neg _ (hy.2.trans hx))).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,history]
  linarith only [mul_nonneg tailK_pos.le (Real.log_nonneg (by linarith : 1 ≤ 1-x))]

theorem gaussian_ratio (ht : 0 ≤ y) (hy : y ≤ x) :
    φ x / φ y ≤ Real.exp (x*(y-x)/2) := by
  rw [φ,φ,← Real.exp_sub,Real.exp_le_exp]
  nlinarith

theorem gaussian_dawson (hx : 0 ≤ x) :
    x * (φ x * ∫ y in (0:ℝ)..x, (φ y)⁻¹) ≤ 2 := by
  let F := fun y => Real.exp (x*(y-x)/2)
  have hc : Continuous F := by unfold F; fun_prop
  have hd (y : ℝ) (_ : y ∈ uIcc (0:ℝ) x) :
      HasDerivAt (fun y => 2 * F y) (x * F y) y := by
    convert (((((hasDerivAt_id' y).sub_const x).const_mul x).div_const 2).exp).const_mul 2 using 1
    unfold F
    ring
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun y => x * F y) volume 0 x :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hi' : Continuous (fun y => x * (φ x * (φ y)⁻¹)) :=
    continuous_const.mul (continuous_const.mul (cont.inv₀ fun y => (pos y).ne'))
  apply (intervalIntegral.integral_mono_on hx (hi'.intervalIntegrable _ _) hi (fun y hy =>
    mul_le_mul_of_nonneg_left (by rw [← div_eq_mul_inv]; exact gaussian_ratio hy.1 hy.2) hx)).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have h₀ : 0 < F 0 := Real.exp_pos _
  rw [show F x = 1 by simp [F]]
  linarith

theorem dawson_bound (hx : 0 ≤ x) :
    φ x * (∫ y in (0:ℝ)..x, (φ y)⁻¹) ≤ 2 := by
  rcases le_total x 1 with h|h
  · rw [← intervalIntegral.integral_const_mul]
    have hc := cont.inv₀ (fun y => (pos y).ne')
    apply (intervalIntegral.integral_mono_on hx
      ((continuous_const.mul hc).intervalIntegrable _ _)
        (intervalIntegrable_const (c := (1:ℝ))) ?_).trans
    · simp [intervalIntegral.integral_const]; linarith
    intro y hy
    change φ x * (φ y)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one (pos y),φ,φ,Real.exp_le_exp]
    linarith only [pow_le_pow_left₀ hy.1 hy.2 2]
  have hi := gaussian_dawson hx
  have hh : 0 ≤ ∫ y in (0:ℝ)..x, (φ y)⁻¹ :=
    intervalIntegral.integral_nonneg hx (fun y _ => (inv_pos.mpr (pos _)).le)
  exact (le_mul_of_one_le_left (mul_nonneg (pos _).le hh) h).trans hi

theorem back_remainder (ha : a ≤ 0) (hx : 0 ≤ x) :
    back a x - φ x * history a ≤ 2*N ∧
    x * (back a x - φ x * history a) ≤ 2*N := by
  have hc := cont.inv₀ (fun y => (pos y).ne')
  have hi : (∫ y in (0:ℝ)..x, ratio a y) ≤ N * ∫ y in (0:ℝ)..x, (φ y)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx ((cratio _).intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    intro y _
    rw [ratio,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (segment_bound _ _) (inv_pos.mpr (pos _)).le
  have hh : back a x - φ x * history a ≤ N * (φ x * ∫ y in (0:ℝ)..x, (φ y)⁻¹) := by
    rw [back,← intervalIntegral.integral_add_adjacent_intervals
      ((cratio a).intervalIntegrable a 0) ((cratio a).intervalIntegrable _ x)]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (history_bound ha le_rfl) hi) (pos x).le]
  exact ⟨hh.trans (by linarith only [mul_le_mul_of_nonneg_left (dawson_bound hx) N_pos.le]),
    (mul_le_mul_of_nonneg_left hh hx).trans (by
      linarith only [mul_le_mul_of_nonneg_left (gaussian_dawson hx) N_pos.le])⟩

theorem back_bound (ha : a ≤ 0) (hx : a ≤ x) :
    back a x ≤ φ x * history a + 2*N := by
  rcases le_total x 0 with ht|ht
  · exact (mul_le_mul_of_nonneg_left (history_bound hx ht) (pos x).le).trans
      (le_add_of_nonneg_right (by have := N_pos; positivity))
  linarith only [(back_remainder ha ht).1]

theorem shifted_back (ha : a ≤ 0) (hx : a ≤ x) (hh : 0 ≤ h) :
    h * back a x ≤ h * history a * φ x + 2*N*(1+|x-h|) := by
  have hn := N_pos
  rcases le_total x 0 with ht|ht
  · have h₁ : back a x ≤ φ x * history a :=
      mul_le_mul_of_nonneg_left (history_bound hx ht) (pos x).le
    linarith only [mul_le_mul_of_nonneg_left h₁ hh,
      show 0 ≤ 2*N*(1+|x-h|) by positivity]
  rcases le_total x h with hu|hu
  · have h₁ := back_remainder ha ht
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [h₁.2,mul_le_mul_of_nonneg_left h₁.1 (sub_nonneg.mpr hu)]
  have h₁ := (back_remainder ha ht).2
  by_cases hr : back a x ≤ φ x * history a
  · linarith only [mul_le_mul_of_nonneg_left hr hh,show 0 ≤ 2*N*(1+|x-h|) by positivity]
  have h₂ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (le_of_not_ge hr))
  linarith only [h₁,h₂,mul_nonneg hn.le (abs_nonneg (x-h))]

end Gaussian
end ReturnLaws
