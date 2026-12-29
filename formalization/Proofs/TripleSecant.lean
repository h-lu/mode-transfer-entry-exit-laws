module

public import Statement
public import Proofs.TripleTuning

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Convexity of the unnormalized two-jump coefficient -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
variable {f l : ℝ}

theorem exp_tangent (s t : ℝ) :
    Real.exp s + (t-s)*Real.exp s ≤ Real.exp t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-s)) (Real.exp_pos s).le
  rw [← Real.exp_add,sub_add_cancel] at h
  linarith only [h]

theorem exp_secant (hl : l ≤ d) (hf : d ≤ f) (A M : ℝ) :
    (f-d)*(Real.exp (A+M*d) - Real.exp (A+M*l)) ≤
      (d-l)*(Real.exp (A+M*f) - Real.exp (A+M*d)) := by
  linarith only [mul_le_mul_of_nonneg_left (exp_tangent (A+M*d) (A+M*l)) (sub_nonneg.mpr hf),
    mul_le_mul_of_nonneg_left (exp_tangent (A+M*d) (A+M*f)) (sub_nonneg.mpr hl)]

theorem integral_secant {a b : ℝ} (hab : a ≤ b)
    {U V W : ℝ → ℝ} (hU : Continuous U) (hV : Continuous V) (hW : Continuous W)
    (h : ∀ x ∈ Icc a b, (f-d)*(V x - U x) ≤ (d-l)*(W x - V x)) :
    (f-d)*((∫ x in a..b, V x) - ∫ x in a..b, U x) ≤
      (d-l)*((∫ x in a..b, W x) - ∫ x in a..b, V x) := by
  rw [← intervalIntegral.integral_sub (hV.intervalIntegrable _ _) (hU.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (hW.intervalIntegrable _ _) (hV.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    ((continuous_const.fun_mul (hV.fun_sub hU)).intervalIntegrable _ _)
    ((continuous_const.fun_mul (hW.fun_sub hV)).intervalIntegrable _ _) h

def pairKernel (e d x t : ℝ) := weight e d 2 1 x * weight e d 1 0 t

theorem pairKernel_eq (e d x t : ℝ) : pairKernel e d x t =
    Real.exp ((-((x+1)^2+(t+1)^2)/2)/e + ((x-t)/e)*d) := by
  rw [pairKernel,weight,weight,F₁,F₂,F₀,F₁,← Real.exp_add]
  congr 1
  ring

theorem two_secant (hv : b 0 < v) (e : ℝ) (hl : l ≤ d) (hf : d ≤ f) :
    (f-d)*(two e d 1 2 v - two e l 1 2 v) ≤
      (d-l)*(two e f 1 2 v - two e d 1 2 v) := by
  simp only [two,step]
  apply integral_secant (entry_lt hv).le ((cw _ _ _ _).fun_mul (cone _ _ _))
    ((cw _ _ _ _).fun_mul (cone _ _ _)) ((cw _ _ _ _).fun_mul (cone _ _ _))
  intro x hx
  simp only [one,step,mul_one,← intervalIntegral.integral_const_mul]
  apply integral_secant hx.1 (continuous_const.fun_mul (cw _ _ _ _))
    (continuous_const.fun_mul (cw _ _ _ _)) (continuous_const.fun_mul (cw _ _ _ _))
  intro t _
  rw [← pairKernel,← pairKernel,← pairKernel,pairKernel_eq,pairKernel_eq,pairKernel_eq]
  exact exp_secant hl hf _ _

open Gaussian

theorem two_div_root (he : 0 < e) (d v : ℝ) :
    two e d 1 2 v / Real.sqrt e = Real.exp (q e d) *
      pairMass (z e d) (scaled e (-2)) (scaled e v) := by
  have ht : Real.sqrt e * Real.exp (z e d ^ 2) = Real.exp (q e d) := by
    rw [← exp_logScale he,← Real.exp_add,q]
    congr 1
    ring
  rw [two_middle he,← ht,div_eq_iff (Real.sqrt_pos.mpr he).ne']
  linear_combination -Real.exp (z e d ^ 2) * pairMass (z e d) (scaled e (-2)) (scaled e v) *
    Real.sq_sqrt he.le

theorem fixed_pair (hv : b 0 < v) (t : ℝ) :
    Tendsto (fun e => pairMass (z e (tune t e)) (scaled e (-2)) (scaled e v))
      (𝓝[>] 0) (𝓝 (2*Real.pi)) := by
  have ho : Tendsto (fun e => ordered (z e (tune t e))) (𝓝[>] 0) (𝓝 (2*Real.pi)) := by
    have hc : Tendsto (fun e => cdf (Real.sqrt 2 * z e (tune t e))) (𝓝[>] 0) (𝓝 1) :=
      cdf_lim.comp ((z_large t).const_mul_atTop (by positivity))
    simpa only [ordered_cdf,mul_one] using hc.const_mul (2*Real.pi)
  have hsmall := ScaleLimit.id_zero.const_mul (48*N)
  rw [mul_zero] at hsmall
  have hlim := ho.sub hsmall
  rw [sub_zero] at hlim
  have h : Small fun e => 0 ≤ ordered (z e (tune t e)) -
      pairMass (z e (tune t e)) (scaled e (-2)) (scaled e v) ∧
      ordered (z e (tune t e)) - pairMass (z e (tune t e)) (scaled e (-2)) (scaled e v)
        ≤ 48*N*e := by
    filter_upwards [ScaleLimit.pos,small_cut,(tuning t).2] with e he hs hd
    have hr := (scaled_cut hv (d_small hd) he hs).pair
    rw [Real.sq_sqrt he.le] at hr
    exact ⟨hr.1,(Cut.remove_factor hr.1).trans hr.2⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim ho
  · filter_upwards [h] with e he
    linarith only [he.2]
  · exact h.mono fun _ he => sub_nonneg.mp he.1

theorem fixed_two (hv : b 0 < v) (t : ℝ) :
    Tendsto (fun e => two e (tune t e) 1 2 v / Real.sqrt e)
      (𝓝[>] 0) (𝓝 (Real.exp t * (2*Real.pi))) := by
  apply ((fixed_pair hv t).const_mul (Real.exp t)).congr'
  filter_upwards [ScaleLimit.pos,q_tune t] with e he hq
  rw [two_div_root he,hq]

theorem tuned_difference (s t : ℝ) :
    Tendsto (fun e => (tune t e-tune s e) / Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
  apply ((tendsto_const_nhds (x := t-s)).div_atTop
    ((z_large t).atTop_add_atTop (z_large s))).congr'
  filter_upwards [q_tune t,q_tune s,(z_large t).eventually (eventually_gt_atTop 0),
    (z_large s).eventually (eventually_gt_atTop 0)] with e ht hs ht' hs'
  rw [sub_div (tune t e)]
  change (t-s) / _ = z e (tune t e) - z e (tune s e)
  rw [div_eq_iff (add_pos ht' hs').ne']
  unfold q at ht hs
  linarith

theorem fixed_slope (hv : b 0 < v) (M : ℝ) (hst : s < t) :
    Small fun e => M*(tune t e - tune s e) < two e (tune t e) 1 2 v - two e (tune s e) 1 2 v := by
  have ha := (tuned_difference s t).const_mul M
  rw [mul_zero] at ha
  have hb := (fixed_two hv t).sub (fixed_two hv s)
  have hp := sub_pos.mpr (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hst)
    (by positivity : 0 < 2*Real.pi))
  filter_upwards [ScaleLimit.pos,ha.eventually_lt hb hp] with e he h
  rw [← mul_div_assoc,← sub_div,div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr he)] at h
  exact h

theorem transfer_slope (hv : b 0 < v) (e M : ℝ) (hl : l < d) (hf : d < f)
    (h : M*(d-l) < two e d 1 2 v - two e l 1 2 v) :
    M*(f-d) < two e f 1 2 v - two e d 1 2 v := by
  have hi := (mul_lt_mul_of_pos_left h (sub_pos.mpr hf)).trans_le (two_secant hv e hl.le hf.le)
  exact (mul_lt_mul_iff_right₀ (sub_pos.mpr hl)).mp (by linarith only [hi])

theorem steep (hv : b 0 < v) (l M : ℝ) :
    Small fun e => ∀ d f, 0 < d → l ≤ q e d → d < f →
      M*(f-d) < two e f 1 2 v - two e d 1 2 v := by
  let a := l-2
  let b := l-1
  have hab : a < b := by unfold a b; linarith
  filter_upwards [ScaleLimit.pos,fixed_slope hv M hab,q_tune a,q_tune b,(tuning a).2]
    with e he hs ha hb hd d f hd' hq hdf
  have h₁ : tune a e < tune b e := by
    by_contra! h
    have h₀ := q_mono he (hd.1.trans_le (tune_mono he hab.le)).le h
    linarith
  have h₂ : tune b e < d := by
    by_contra! h
    have h₀ := q_mono he hd'.le h
    unfold b at *
    linarith
  exact transfer_slope hv e M h₂ hdf (transfer_slope hv e M h₁ h₂ hs)

end Triple
end ReturnLaws
