module

public import Statement
public import Proofs.FrequencyResolved

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Fixed detuning, including equality at the transition -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
variable {C K ξ c : ℝ} {R : ℝ → Set ℝ}

def FixedLeading (D : Oscillator) (ν : ℝ) (w : ℝ → ℂ) (a : ℝ) :=
  Tendsto (fun e => e*Real.log ‖w e‖) (𝓝[>] 0) (𝓝 a) ∧
    Small fun e => 0 < ‖w e‖ ∧ ‖D.P e ν - w e‖ ≤ 1/2 * ‖w e‖ ∧ D.N₀ e ν ≤ 3/2 * ‖w e‖

theorem Analytic.below (h : D.Analytic) (hv : ν ∈ band) (hn : ν ≤ 2) :
    D.FixedLeading ν (fun e => D.P₁ e ν) 0 := by
  have ha := norm_pos_iff.mpr (h.α_ne hv)
  have hb := norm_pos_iff.mpr (h.β_ne ν)
  constructor
  · have hl := (ScaleLimit.id_zero.mul_const (Real.log ‖D.α ν‖)).add
      (ScaleLimit.log_small.div_const 2)
    simp only [zero_mul,zero_div,add_zero] at hl
    apply hl.congr'
    filter_upwards [ScaleLimit.pos] with e he
    rw [(D.sizes he ν).1,Real.log_mul ha.ne' (Real.sqrt_pos.mpr he).ne',Real.log_sqrt he.le]
    ring
  have ht := ((length_small 1).const_mul (2*‖D.β ν‖)).eventually_lt_const
    (show 2*‖D.β ν‖*0 < ‖D.α ν‖ by rwa [mul_zero])
  filter_upwards [ht,ScaleLimit.pos] with e hs he
  rw [root_scale] at hs
  have hi : ‖incident e ν‖ ≤ 1 := by
    rw [incident_norm,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hv.1]) he.le
  have h₁ := mul_le_mul_of_nonneg_right hs.le (Real.sqrt_nonneg e)
  rw [mul_assoc (2*‖D.β ν‖),Real.mul_self_sqrt he.le] at h₁
  have h₂ := mul_le_of_le_one_right (mul_pos hb he).le hi
  rw [P,add_sub_cancel_left,N₀,(D.sizes he ν).1,(D.sizes he ν).2]
  exact ⟨mul_pos ha (Real.sqrt_pos.mpr he),by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩

theorem Analytic.above (h : D.Analytic) (hn : 2 < ν) :
    D.FixedLeading ν (fun e => D.P₂ e ν) ((ν^2-4)/2) := by
  have hb := norm_pos_iff.mpr (h.β_ne ν)
  have hξ : 0 < (ν^2-4)/2 := by nlinarith
  constructor
  · have hl := ((ScaleLimit.id_zero.mul_const (Real.log ‖D.β ν‖)).add
      ScaleLimit.log_small).add_const ((ν^2-4)/2)
    simp only [zero_mul,zero_add] at hl
    apply hl.congr'
    filter_upwards [ScaleLimit.pos] with e he
    rw [(D.sizes he ν).2,incident_norm,Real.log_mul hb.ne' (by positivity),
      Real.log_mul he.ne' (Real.exp_pos _).ne',Real.log_exp]
    field_simp
    ring
  filter_upwards [ScaleLimit.grows hξ (2*‖D.α ν‖/‖D.β ν‖) 1,root_regime] with e hs r
  rw [Real.rpow_one,div_lt_iff₀ hb] at hs
  have h₁ := mul_le_of_le_one_right (norm_nonneg (D.α ν)) r.small
  rw [P,add_sub_cancel_right,N₀,(D.sizes r.pos ν).1,(D.sizes r.pos ν).2,incident_norm]
  have := r.pos
  exact ⟨by positivity,by linarith only [h₁,hs],by linarith only [h₁,hs]⟩

namespace FixedLeading
variable {w : ℝ → ℂ} {a : ℝ} (h : D.FixedLeading ν w a)
include h

theorem resolved : D.Resolved (fun _ => {ν}) := by
  intro tol ht
  have hl := ((length_small 1).const_mul 3).eventually_lt_const
    (show (3:ℝ)*0 < tol by rwa [mul_zero])
  filter_upwards [root_regime,h.2,hl] with e r hh hs
  intro v hv
  have hv' : v = ν := hv.2
  subst v
  rw [root_scale] at hs
  have hp := (relative_log hh.1 (le_refl (1/2:ℝ)) hh.2.1).1
  have hn : 0 < D.N₀ e ν := lt_of_lt_of_le (by linarith only [hh.1,hp] : 0 < ‖D.P e ν‖)
    (norm_add_le _ _)
  have hr : 1/3 ≤ D.ratio e ν := by
    rw [ratio,le_div_iff₀ hn]
    linarith only [hp,hh.2.2]
  have hpos : 0 < D.ratio e ν := by linarith
  refine ⟨hpos,(div_lt_iff₀ hpos).mpr ?_⟩
  linarith only [hs,r.log_root,mul_le_mul_of_nonneg_left hr ht.le]

theorem limit : Tendsto (fun e => e*Real.log ‖D.P e ν‖) (𝓝[>] 0) (𝓝 a) := by
  have h₀ : Tendsto (fun e => e*Real.log ‖D.P e ν‖ - e*Real.log ‖w e‖)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ScaleLimit.id_zero
    filter_upwards [ScaleLimit.pos,h.2] with e he hh
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos he]
    exact mul_le_of_le_one_right he.le
      ((relative_log hh.1 (le_refl (1/2:ℝ)) hh.2.1).2.trans (by norm_num))
  simpa only [sub_add_cancel,zero_add] using h₀.add h.1

theorem hit (hd : D.Analytic) (hv : ν ∈ band) (tol : ℝ) (ht : 0 < tol) :
    Small fun e => ∃ x, D.Hit e ν x ∧ |x - Real.sqrt (5+ν^2 - 2*a)| < tol := by
  obtain ⟨C,hC,hsel⟩ := hd.selection
  have hs := hsel (fun _ => {ν}) h.resolved
  have ht' : 0 < tol/2 := by positivity
  have hl := (tendsto_const_nhds (x := 5+ν^2) |>.sub (h.limit.const_mul 2)).sqrt
  filter_upwards [hs,h.resolved 1 one_pos,ScaleLimit.mul_small C ht',ScaleLimit.pos,
    Metric.tendsto_nhds.mp hl _ ht'] with e hh hr hb he hg
  have hm : ν ∈ band ∩ ({ν} : Set ℝ) := ⟨hv,rfl⟩
  obtain ⟨_,_,x,_,hx,_,h₁,_⟩ := hh ν hm
  have hn := mul_lt_mul_of_pos_left (hr ν hm).2 (mul_pos hC he)
  rw [mul_one,← mul_div_assoc] at hn
  rw [show C * e * (e * logScale e) = C * e^2 * logScale e by ring] at hn
  rw [Real.dist_eq,← mul_assoc (2:ℝ) e] at hg
  refine ⟨x,hx,(abs_sub_le _ (Real.sqrt (5+ν^2-2*e*Real.log ‖D.P e ν‖)) _).trans_lt ?_⟩
  linarith only [h₁,hn,hb,hg]

end FixedLeading

theorem Analytic.fixed (h : D.Analytic) (hv : ν ∈ band) :
    D.Resolved (fun _ => {ν}) ∧ ∀ tol > 0, Small fun e =>
      ∃ x, D.Hit e ν x ∧ |x - min (Real.sqrt (5+ν^2)) 3| < tol := by
  rcases le_or_gt ν 2 with hn|hn
  · have hh := h.below hv hn
    have hs : Real.sqrt (5+ν^2) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [hv.1]⟩
    rw [min_eq_left hs]
    exact ⟨hh.resolved,fun tol ht => by simpa only [mul_zero,sub_zero] using hh.hit h hv tol ht⟩
  have hh := h.above hn
  have hs : 3 ≤ Real.sqrt (5+ν^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [min_eq_right hs]
  have heq : Real.sqrt (5+ν^2-2*((ν^2-4)/2)) = 3 := by
    rw [show 5+ν^2-2*((ν^2-4)/2) = 3^2 by ring,Real.sqrt_sq (by norm_num)]
  exact ⟨hh.resolved,fun tol ht => by simpa only [heq] using hh.hit h hv tol ht⟩

end Oscillator
end ReturnLaws
