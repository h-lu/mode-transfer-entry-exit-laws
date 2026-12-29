module

public import Statement
public import Proofs.ExteriorAngle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Bounded speed, total variation and nonvanishing lengths -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open scoped Real

theorem angle_rate (t : ℝ) : 1/(1+t^2) ≤ 1 :=
  by rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])

theorem speed_limit (hr : 0 < r) (hu : r ≤ 1) (m : ℕ) (t : ℝ) :
    0 ≤ variation m r t ∧ variation m r t ≤ 2 := by
  unfold variation
  exact ⟨by positivity,(add_le_add (angle_rate t) (pow_le_one₀ hr.le hu)).trans_eq (by norm_num)⟩

theorem speed_cont (m : ℕ) (r : ℝ) : Continuous (variation m r) := by
  unfold variation
  fun_prop (disch := intro; positivity)

theorem sweep_rate (hr : 0 < r) (hu : r ≤ 1) (m : ℕ) (c t : ℝ) :
    ∃ v, HasDerivAt (sweep m c r) v t ∧ ‖v‖ ≤ 1 ∧ ‖v‖ ≤ variation m r t := by
  have hd := (hasDerivAt_const t r).prodMk ((Real.hasDerivAt_arctan t).prodMk
    (((hasDerivAt_id' t).const_mul (r^m)).const_add c))
  refine ⟨_,hd,?_⟩
  simp only [Prod.norm_def,norm_zero,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1/(1+t^2) by positivity),abs_of_pos (pow_pos hr _)]
  exact ⟨max_le zero_le_one (max_le (angle_rate _) (pow_le_one₀ hr.le hu)),
    max_le (speed_limit hr hu m t).1 (max_le (le_add_of_nonneg_right (pow_pos hr _).le)
      (le_add_of_nonneg_left (by positivity)))⟩

theorem speed_integral (m : ℕ) (r s t : ℝ) :
    (∫ x in s..t, variation m r x) = (Real.arctan t + r^m*t) - (Real.arctan s + r^m*s) := by
  have hv (x : ℝ) : HasDerivAt (fun x => Real.arctan x + r^m*x) (variation m r x) x := by
    simpa only [variation,mul_one] using
      (Real.hasDerivAt_arctan x).fun_add ((hasDerivAt_id' x).const_mul (r^m))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x)
    ((speed_cont _ _).intervalIntegrable _ _)

theorem speed_total (hi : ∀ t ∈ Icc u v, z+r^m*t ∈ Icc a b) (hK : π+(b-a) ≤ K) :
    OnPairs u v fun s t => (∫ x in s..t, variation m r x) ≤ K := by
  intro s hs t ht
  rw [speed_integral]
  linarith only [(hi s hs).1,(hi t ⟨hs.1.trans ht.1,ht.2⟩).2,
    Real.arctan_lt_pi_div_two t,Real.neg_pi_div_two_lt_arctan s,hK]

theorem Powers.stretch (hp : G.Powers k m J a b) (hr : 0 < r) (hu : r ≤ 1)
    (hK : 1 ≤ K) (hL : π+(b-a) ≤ K) (hst : s < t) (hl : 1 ≤ K*(t-s))
    (hi : ∀ x ∈ Icc s t, G.c+r^m*x ∈ Icc a b)
    (hh : ∀ x ∈ Icc s t, Window.Point (G.angular k m J) (sweep m G.c r x) K) :
    Window.Stretch (G.current k m J r) s t K :=
  Window.stretch_curve (hp.current_smooth hr hi) hK hst hl
    (fun x hx => ⟨_,Real.cos_arctan_pos x,Real.cos_le_one _,hp.clock hr (hi _ hx)⟩)
    (speed_cont m r).continuousOn (fun x _ => speed_limit hr hu m x) (speed_total hi hL)
    (fun x _ => sweep_rate hr hu m G.c x) hh

end Graded
end ReturnLaws
