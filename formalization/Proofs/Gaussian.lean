module

public import Statement
public import Proofs.TriplePaths

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Normal integrals and their unnormalized distribution function -/

namespace Gaussian
variable {a b c x y z h : ℝ}

def φ (x : ℝ) := Real.exp (-(x^2)/2)
def N := Real.sqrt (2 * Real.pi)
def G (x : ℝ) := ∫ t in Iic x, φ t
def Q (x : ℝ) := ∫ t in Ioi x, φ t

theorem N_pos : 0 < N := by unfold N; positivity

theorem N_sq : N^2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
theorem N_eq : N = Real.sqrt 2 * Real.sqrt Real.pi := Real.sqrt_mul (by norm_num) _

theorem pos (x : ℝ) : 0 < φ x := Real.exp_pos _
theorem le_one (x : ℝ) : φ x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
@[simp] theorem neg (x : ℝ) : φ (-x) = φ x := by simp [φ]
@[simp] theorem zero : φ 0 = 1 := by simp [φ]
theorem square (x : ℝ) : φ x ^ 2 = Real.exp (-x^2) := by
  rw [sq,φ,← Real.exp_add]
  congr 1
  ring

theorem cont : Continuous φ := by unfold φ; fun_prop

theorem deriv (x : ℝ) : HasDerivAt φ (-x*φ x) x := by
  convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1
  · rfl
  · simp [φ]; ring

theorem gaussian : φ = fun x => Real.exp (-(1/2:ℝ)*x^2) := by
  ext x
  rw [φ]
  congr 1
  ring

theorem integrable : Integrable φ := by
  rw [gaussian]
  exact integrable_exp_neg_mul_sq (by norm_num)

theorem integral : (∫ t, φ t) = N := by
  rw [gaussian,integral_gaussian,N,show Real.pi/(1/2) = 2*Real.pi by ring]

theorem integral_sq : (∫ t, φ t ^ 2) = Real.sqrt Real.pi := by
  simp_rw [square]
  simpa using integral_gaussian 1

theorem Q_pos (x : ℝ) : 0 ≤ Q x := integral_nonneg (fun t => (pos t).le)
theorem G_pos (x : ℝ) : 0 ≤ G x := integral_nonneg (fun t => (pos t).le)

theorem total (x : ℝ) : G x + Q x = N :=
  (intervalIntegral.integral_Iic_add_Ioi (integrable.integrableOn)
    (integrable.integrableOn)).trans integral

theorem G_le (x : ℝ) : G x ≤ N := by linarith [total x,Q_pos x]

theorem Q_zero : Q 0 = N / 2 := by
  rw [Q,gaussian,integral_gaussian_Ioi,N,show Real.pi/(1/2) = 2*Real.pi by ring]

theorem G_zero : G 0 = N / 2 := by linarith [total 0,Q_zero]

theorem G_sub (a b : ℝ) : G b - G a = ∫ t in a..b, φ t :=
  intervalIntegral.integral_Iic_sub_Iic integrable.integrableOn integrable.integrableOn

theorem G_mono : Monotone G := fun a b hab => sub_nonneg.mp
  ((G_sub a b).symm ▸ intervalIntegral.integral_nonneg hab (fun t _ => (pos t).le))

theorem G_neg (x : ℝ) : G (-x) = Q x := by
  have hs := intervalIntegral.integral_comp_neg (a := 0) (b := x) φ
  simp only [neg,neg_zero,← G_sub] at hs
  linarith [total x,G_zero]

theorem G_deriv (x : ℝ) : HasDerivAt G (φ x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 x)
    cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  exact (h.const_add (G 0)).congr_of_eventuallyEq (Eventually.of_forall (fun t => by
    dsimp only
    rw [← G_sub]; ring))

theorem G_cont : Continuous G := continuous_iff_continuousAt.mpr fun _ => (G_deriv _).continuousAt


theorem mills (hx : 0 < x) :
    Q x ≤ φ x / x ∧ |Q x - φ x / x| ≤ φ x / x^3 := by
  let f := fun t => φ t / t^2
  have hb (t : ℝ) (ht : t ∈ Ioi x) : 0 ≤ f t ∧ f t ≤ φ t / x^2 := by
    have ht' : x < t := ht
    unfold f
    exact ⟨div_nonneg (pos _).le (sq_nonneg _),
      div_le_div_of_nonneg_left (pos _).le (by positivity) (by gcongr)⟩
  have hf : IntegrableOn f (Ioi x) := by
    refine (integrable.div_const (x^2)).integrableOn.mono'
      (show Measurable f by unfold f φ; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hb t ht).1]
    exact (hb t ht).2
  have hd (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt (fun t => -φ t/t) (φ t + f t) t := by
    have hp := hx.trans_le ht
    convert (deriv t).neg.div (hasDerivAt_id' t) hp.ne' using 1
    · simp only [f, Pi.neg_apply]
      field_simp
      ring
  have ht : Tendsto (fun t => -φ t/t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds.div_atTop (a := -1) tendsto_id)
      (tendsto_const_nhds (x := (0:ℝ)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t hp
      exact div_le_div_of_nonneg_right (neg_le_neg (le_one _)) hp.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t hp
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos _).le) hp.le
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable.integrableOn.add hf) ht
  rw [integral_add integrable.integrableOn hf,zero_sub,neg_div,neg_neg] at hi
  have hi' : Q x + (∫ t in Ioi x, f t) = φ x / x := hi
  have h₁ : 0 ≤ ∫ t in Ioi x, f t := setIntegral_nonneg measurableSet_Ioi (fun t ht => (hb t ht).1)
  have hq : Q x ≤ φ x / x := by linarith only [hi',h₁]
  refine ⟨hq,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hq),neg_sub,← hi',add_sub_cancel_left]
  have hh := setIntegral_mono_on hf (integrable.div_const (x^2)).integrableOn
    measurableSet_Ioi (fun t ht => (hb t ht).2)
  rw [integral_div] at hh
  apply hh.trans
  apply (div_le_div_of_nonneg_right hq (sq_nonneg _)).trans
  field_simp

  exact le_rfl

theorem Q_le {x : ℝ} (hx : 1 ≤ x) : Q x ≤ φ x :=
  (mills (by linarith : 0 < x)).1.trans (div_le_self (pos _).le hx)

theorem Q_lim : Tendsto Q atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 0))
    (tendsto_const_nhds.div_atTop (a := 1) tendsto_id) (Eventually.of_forall Q_pos)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (mills hx).1.trans (div_le_div_of_nonneg_right (le_one _) hx.le)

theorem G_lim : Tendsto G atTop (𝓝 N) := by
  convert (tendsto_const_nhds (x := N)).sub Q_lim using 1
  · ext x
    exact (eq_sub_iff_add_eq.mpr (total x))
  · simp

theorem G_le_small (hx : 1 ≤ -x) : G x ≤ φ x := by
  simpa only [← G_neg,neg_neg,neg] using Q_le hx

end Gaussian
end ReturnLaws
