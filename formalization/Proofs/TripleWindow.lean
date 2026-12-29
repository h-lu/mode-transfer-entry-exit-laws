module

public import Statement
public import Proofs.TripleThird
public import Proofs.TripleTuning

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform small parameters in a compact logarithmic window -/

theorem ScaleLimit.root_logs (p : ℕ) :
    Tendsto (fun e => Real.sqrt e * logScale e ^ p) (𝓝[>] 0) (𝓝 0) := by
  by_cases hp : p = 0
  · simpa [hp,← root_scale] using length_small 1
  have ha : 0 < (p:ℝ) := by positivity
  have h := (tendsto_log_mul_rpow_nhdsGT_zero
    (show 0 < (1/2:ℝ)/p by positivity)).neg.pow p
  rw [neg_zero,zero_pow hp] at h
  apply h.congr'
  filter_upwards [ScaleLimit.pos] with e he
  rw [logScale_eq,Real.sqrt_eq_rpow,← neg_mul,mul_pow,
    ← Real.rpow_mul_natCast he.le,div_mul_cancel₀ _ ha.ne',mul_comm]

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian
variable {Q : ℝ}

def histK := 5 * tailK
theorem histK_pos : 0 < histK := mul_pos (by norm_num) tailK_pos

theorem z_grows (Q M : ℝ) :
    Small fun e => ∀ d, 0 < d → |q e d| ≤ Q → M ≤ z e d := by
  filter_upwards [ScaleLimit.pos,logScale_tendsto.eventually
    (eventually_ge_atTop (2*(M^2+Q)))] with e he hl
  intro d hd hq
  apply le_of_sq_le_sq _ (by unfold z; positivity)
  unfold q at hq
  linarith only [hl,(abs_le.mp hq).1]

structure Window (Q e d : ℝ) : Prop extends RootRegime e where
  cut : Real.sqrt e ≤ 1/2
  offset : d ∈ Ioc (0:ℝ) (1/4)
  compact : |q e d| ≤ Q
  large : 1 ≤ z e d
  moderate : z e d ^ 2 ≤ logScale e
  logs : Real.sqrt e * logScale e ^ 4 ≤ 1
  tiny : (4*histK^2*Real.exp Q)*(Real.sqrt e * logScale e ^ 4) ≤ 1

theorem window (Q : ℝ) :
    Small fun e => ∀ d ∈ Ioc (0:ℝ) (1/4), |q e d| ≤ Q → Window Q e d := by
  have h := (ScaleLimit.root_logs 4).const_mul (4*histK^2*Real.exp Q)
  rw [mul_zero] at h
  filter_upwards [root_regime,small_cut,z_grows Q 1,
    logScale_tendsto.eventually (eventually_ge_atTop (2*Q)),
    (ScaleLimit.root_logs 4).eventually_lt_const one_pos,h.eventually_lt_const one_pos]
      with e r hh hg hl hs hk d hd hq
  refine ⟨r,hh,hd,hq,hg d hd.1 hq,?_,hs.le,hk.le⟩
  unfold q at hq
  linarith only [hl,(abs_le.mp hq).2]

namespace Window
variable (w : Window Q e d)
include w

theorem dpos : 0 < d := w.offset.1
theorem dabs : |d| ≤ 1/4 := d_small w.offset
theorem zpos : 0 < z e d := one_pos.trans_le w.large
theorem zlog : z e d ≤ logScale e := le_trans (by nlinarith [w.large] : z e d ≤ z e d ^ 2)
  w.moderate

theorem exp_q : Real.exp (-q e d) ≤ Real.exp Q :=
  Real.exp_le_exp.mpr ((neg_le_abs _).trans w.compact)
theorem exp_q' : Real.exp (q e d) ≤ Real.exp Q :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans w.compact)

theorem barrier_z : barrier e d = Real.exp (-(z e d)^2) := by
  rw [barrier,max_eq_left w.dpos.le,z,div_pow,Real.sq_sqrt w.pos.le,neg_div]

theorem barrier_q : barrier e d = Real.sqrt e * Real.exp (-q e d) := by
  rw [w.barrier_z,← exp_logScale w.pos,← Real.exp_add,q]
  congr 1
  ring

theorem barrier_bound : barrier e d ≤ Real.sqrt e * Real.exp Q := by
  rw [w.barrier_q]
  exact mul_le_mul_of_nonneg_left w.exp_q w.root.le

theorem cubed : Real.sqrt e * logScale e ^ 2 * z e d ^ 3 ≤ 1 := by
  have h : z e d ^ 3 ≤ logScale e ^ 2 := by
    rw [pow_succ,sq (logScale e)]
    exact mul_le_mul w.moderate w.zlog w.zpos.le w.log_pos.le
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  convert w.logs using 1
  ring

theorem root_cube : Real.sqrt e * z e d ^ 3 ≤ 1 := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ w.log))
      (pow_nonneg w.zpos.le _)) w.cubed

theorem log_cut (hx : 0 ≤ x) (hx' : x ≤ 4/Real.sqrt e) :
    Real.log (1+x) ≤ 5*logScale e := by
  have hh := w.root
  have h : 1+x ≤ 5/Real.sqrt e := by
    rw [le_div_iff₀ hh]
    linarith only [w.small,(le_div_iff₀ hh).mp hx']
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_div (by norm_num) hh.ne',Real.log_sqrt w.pos.le]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),w.log,logScale_eq e]

theorem history_le (hx : x ≤ 0) (hx' : -x ≤ 4/Real.sqrt e) :
    history x ≤ histK * logScale e := by
  rw [history,sub_eq_add_neg,histK]
  linarith only [mul_le_mul_of_nonneg_left (w.log_cut (neg_nonneg.mpr hx) hx') tailK_pos.le]

theorem separated (hx : x ≤ 0) (hx' : -x ≤ 4/Real.sqrt e) :
    Gaussian.Separated x (z e d) := by
  have hz := w.zpos
  have hp := w.log_pos
  have hh := histK_pos
  refine ⟨hx,w.large,le_of_sq_le_sq ?_ zero_le_one⟩
  rw [one_pow,mul_pow,square,← w.barrier_z,mul_pow,mul_pow]
  have h₁ := pow_le_pow_left₀ (history_nonneg hx) (w.history_le hx hx') 2
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w.moderate
    (sq_nonneg (2:ℝ))) h₁ (by positivity) (by positivity)) w.barrier_bound
      (barrier_pos e d).le (by positivity)
  apply h₂.trans
  have hL := pow_le_pow_right₀ w.log (show 3 ≤ 4 by decide)
  have hG := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 4 * histK ^ 2 * Real.exp Q * Real.sqrt e by positivity)
  linarith only [hG,w.tiny]

theorem domain (hv : b 0 < v) :
    Cut (Real.sqrt e) (z e d) (scaled e (-2)) (scaled e v) :=
  scaled_cut hv w.dabs w.pos w.cut

omit w in
theorem begin_size : -scaled e (-2) ≤ 2/Real.sqrt e := by
  unfold scaled
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

omit w in
theorem end_size (hv' : v ≤ 0.64) : scaled e v ≤ 2/Real.sqrt e :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem separated_cut {a b : ℝ} (r : Cut (Real.sqrt e) (z e d) a b)
    (ha : -a ≤ 2/Real.sqrt e) :
    Gaussian.Separated (a+z e d) (z e d) := by
  apply w.separated
  · linarith only [r.left,r.window,r.large,le_abs_self (z e d)]
  · linarith only [w.zpos,ha,div_le_div_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ 4) (Real.sqrt_nonneg e)]

theorem first_loop (hv : b 0 < v) :
    |barrier e d * three e d 1 0 v - Real.sqrt e ^ 3 * (Real.pi / z e d)| ≤
      Real.sqrt e ^ 3 * (triangleK / z e d ^ 3) := by
  have r := w.domain hv
  have ht := r.triple (w.separated_cut r begin_size)
  rw [three_first w.pos,w.barrier_z,mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ Real.sqrt e ^ 3)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem last_loop (hv : b 0 < v) (hv' : v ≤ 0.64) :
    |barrier e d * three e d 2 1 v - Real.sqrt e ^ 3 * (Real.pi / z e d)| ≤
      Real.sqrt e ^ 3 * (triangleK / z e d ^ 3) := by
  have r := (w.domain hv).reflected
  have ht := r.triple (w.separated_cut r (by rw [neg_neg]; exact end_size hv'))
  rw [three_last w.pos d hv,w.barrier_z,mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ Real.sqrt e ^ 3)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)


end Window

def bypassK := histK * N + 20*N

theorem bypassK_pos : 0 < bypassK := by
  have := histK_pos
  have := N_pos
  unfold bypassK
  positivity

theorem Window.bypass (w : Window Q e d) (hv : b 0 < v) (hv' : v ≤ 0.64) :
    |three e d 2 0 v| ≤ Real.sqrt e ^ 3 * (bypassK * logScale e) := by
  let a := Real.sqrt 2 * scaled e (-2)
  let b := Real.sqrt 2 * scaled e v
  have r := w.domain hv
  have ha : a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by linarith only [r.left,r.large])
  have hb : 0 ≤ b := mul_nonneg (by positivity) (by linarith only [r.right,r.large])
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hh (x : ℝ) (hx : x ≤ 2/Real.sqrt e) : Real.sqrt 2*x ≤ 4/Real.sqrt e := by
    apply (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg 2)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h₁ := w.history_le ha (by
    unfold a
    rw [← mul_neg]
    exact hh _ begin_size)
  have h₂ := w.log_cut hb (hh _ (end_size hv'))
  have hc : (Real.sqrt 2)⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt]))
  rw [three_bypass w.pos,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt e ^ 3),
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ ^ 3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_of_le_one_left (abs_nonneg _) hc).trans
  apply (back_integral ha hb).trans
  unfold bypassK
  linarith only [mul_le_mul_of_nonneg_right h₁ N_pos.le,
    mul_le_mul_of_nonneg_left h₂ N_pos.le]

end Triple
end ReturnLaws
