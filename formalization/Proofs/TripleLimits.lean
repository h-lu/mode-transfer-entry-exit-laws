module

public import Statement
public import Proofs.TriplePower
public import Proofs.TripleTuning

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Realization of limiting sections at and beyond the merger balance -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

theorem S_controls (hd : |d| ≤ 1/4) (hx : u ≤ x) (ht : u ≤ t) :
    |x-t| ≤ |S d x - S d t| := by
  rw [S_terminal hd hx,S_terminal hd ht,
    show x^2+x-1+(max d 0)^2 - (t^2+t-1+(max d 0)^2) = (x-t)*(x+t+1) by ring,abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact le_trans (by linarith [show u=0.55 from rfl]) (le_abs_self _)

def residual (B : Op 3) (v e d t : ℝ) := S d t + e * Real.log (|D B v e d|)

theorem limit_hit (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (hδ : 0 < δ)
    (ht : u ≤ t) {f : ℝ → ℝ} (hf : Tuning f)
    (hg : Small fun e => 1 ≤ Real.exp (S (f e) v/e) * |D B v e (f e)|)
    (hr : Tendsto (fun e => residual B v e (f e) t) (𝓝[>] 0) (𝓝 0)) :
    ∃ X : ℝ → ℝ, Tendsto X (𝓝[>] 0) (𝓝 t) ∧ Small fun e => Observed B v δ e (f e) (X e) := by
  have h : Small fun e => ∃ x, Observed B v δ e (f e) x := by
    filter_upwards [hg,hf.2,regime B] with e he hd r
    exact r.hit hB ⟨(terminal_lt hv).le,hv'⟩ hδ (d_small hd) he
  obtain ⟨X,hX⟩ := choose_small h
  refine ⟨X,tendsto_iff_norm_sub_tendsto_zero.mpr ?_,hX⟩
  have hu := ((ScaleLimit.id_zero.pow 2).const_mul (10 * colK B)).add hr.abs
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,abs_zero,
    zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hu
  filter_upwards [hX,hf.2] with e hh hd
  rw [Real.norm_eq_abs]
  apply (S_controls (d_small hd) hh.1.1.le ht).trans
  rw [← add_sub_add_right_eq_sub _ _ (e*Real.log (|D B v e (f e)|))]
  exact (abs_sub _ _).trans (add_le_add hh.2.2.2.1 le_rfl)

theorem residual_b (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (h : mat B 2 0 * P B < 0) (ht : q₀ B < t) :
    Tendsto (fun e => residual B v e (tune t e) (b 0)) (𝓝[>] 0) (𝓝 0) := by
  have hh := ((D_limit hB hv hv' t).abs.log (abs_pos.mpr (main_pos_ratio h ht)).ne')
  have htend := ((tune_zero t).pow 2).add ((ScaleLimit.id_zero.mul hh).add ScaleLimit.log_small)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at htend
  apply htend.congr'
  filter_upwards [ScaleLimit.pos,(tuning t).2,D_power hB hv hv' h ht] with e he hd hD
  have h₀ : 0 < |D B v e (tune t e)| := (Real.rpow_pos_of_pos he _).trans_le hD
  rw [residual,S_terminal (d_small hd) u_b.le,zero_identity,max_eq_left hd.1.le,
    abs_div,abs_of_pos he,Real.log_div h₀.ne' he.ne']
  ring

def level (B : Op 3) (v δ e t d : ℝ) := |amp B v δ e d| * Real.exp (S d t/e)

theorem level_eq (hδ : 0 < δ) (hb : 0 < den B v e d) (t : ℝ) :
    level B v δ e t d * den B v e d = δ * (Real.exp (S d t/e) * |D B v e d|) := by
  rw [level,amp,abs_div,abs_mul,abs_of_pos hδ,abs_of_pos hb,mul_right_comm (_/_),
    div_mul_cancel₀ _ hb.ne']
  ring

theorem level_large (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hδ : 0 < δ) (ht : b 0 < t) :
    Small fun e => ∀ d, |d| ≤ 1/4 → e^(2:ℝ) ≤ |D B v e d| → 1 ≤ level B v δ e t d := by
  have hvv : v ∈ Icc u (0.64 : ℝ) := ⟨(terminal_lt hv).le,hv'⟩
  filter_upwards [regime B,ScaleLimit.grows (terminal_growth ht) (2/δ) 2] with e r hg
  intro d hd hD
  have hh : 2/δ ≤ Real.exp (S d t/e)*|D B v e d| := by
    apply hg.le.trans
    rw [S_terminal hd (terminal_lt ht).le]
    exact mul_le_mul (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) r.pos.le)) hD
        (Real.rpow_nonneg r.pos.le _) (Real.exp_pos _).le
  have hb := r.den_pos hB hd hvv
  rw [← mul_le_mul_iff_left₀ hb,one_mul,level_eq hδ hb]
  exact (r.den_bounds hB hd hvv).2.trans (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hh)

theorem level_exists (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hδ : 0 < δ) (ht : b 0 < t) (h : mat B 2 0 * P B < 0) :
    ∃ f, Tuning f ∧ Small fun e => level B v δ e t (f e) = 1 := by
  let l := q₀ B - 1
  let m := q₀ B + 1
  have hl : l < q₀ B := sub_lt_self _ one_pos
  have hm : q₀ B < m := lt_add_one _
  have hh : Small fun e => ∃ d ∈ Icc (tune l e) (tune m e), level B v δ e t d = 1 := by
    filter_upwards [exists_zero hB hv hv' h hl hm,level_large hB hv hv' hδ ht,
      D_power hB hv hv' h hm,bracket (hl.trans hm).le,regime B] with e hz ha hD hb r
    obtain ⟨d,hd,_,_,hzero⟩ := hz
    have hc := continuous_amp B δ e hv (fun _ h' =>
      (r.den_pos hB (mem_offsets.mp h') ⟨(terminal_lt hv).le,hv'⟩).ne')
    have hcont : ContinuousOn (level B v δ e t) (Icc d (tune m e)) := by
      apply (hc.abs.mul (((continuous_action t).div_const e).rexp.continuousOn)).mono
      intro f hf
      exact mem_offsets.mpr (d_small (hb.2 f ⟨hd.1.trans hf.1,hf.2⟩).1)
    have h₀ : level B v δ e t d = 0 := by simp [level,amp,hzero]
    have h₁ := ha _ (d_small (hb.2 _ (right_mem_Icc.mpr hb.1)).1) hD
    obtain ⟨f,hf,hf'⟩ := intermediate_value_Icc hd.2 hcont
      (show 1 ∈ Icc (level B v δ e t d) (level B v δ e t (tune m e)) from
        ⟨h₀.trans_le zero_le_one,h₁⟩)
    exact ⟨f,⟨hd.1.trans hf.1,hf.2⟩,hf'⟩
  obtain ⟨f,hf⟩ := choose_small hh
  exact ⟨f,tuning_between (hl.trans hm).le (hf.mono fun _ he => he.1),
    hf.mono fun _ he => he.2⟩

theorem level_growth (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hδ : 0 < δ) (ht : b 0 < t) (ht' : t < v) :
    Small fun e => ∀ d, |d| ≤ 1/4 → level B v δ e t d = 1 →
      1 ≤ Real.exp (S d v/e) * |D B v e d| := by
  have ht₀ : 0 < t := lt_trans (by norm_num [u]) (terminal_lt ht)
  have hg : 0 < (v^2 + v) - (t^2 + t) :=
    sub_pos.mpr (add_lt_add_of_le_of_lt (pow_le_pow_left₀ ht₀.le ht'.le _) ht')
  filter_upwards [regime B,ScaleLimit.grows hg (2*δ) 0] with e r h
  intro d hd hd'
  rw [Real.rpow_zero,mul_one] at h
  have h₀ := level_eq hδ (r.den_pos hB hd ⟨(terminal_lt hv).le,hv'⟩) t
  rw [hd',one_mul] at h₀
  have h₁ := (r.den_bounds hB hd ⟨(terminal_lt hv).le,hv'⟩).1.trans_eq h₀
  have he : S d v/e = ((v^2+v)-(t^2+t))/e + S d t/e := by
    rw [S_terminal hd (terminal_lt hv).le,S_terminal hd (terminal_lt ht).le]
    ring
  rw [he,Real.exp_add,mul_assoc]
  linarith only [h₁,mul_le_mul_of_nonneg_right h.le
    (mul_nonneg (Real.exp_pos (S d t/e)).le (abs_nonneg (D B v e d)))]

theorem residual_level (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Tuning f)
    (hl : Small fun e => level B v δ e t (f e) = 1) :
    Tendsto (fun e => residual B v e (f e) t) (𝓝[>] 0) (𝓝 0) := by
  have hden : Tendsto (fun e => den B v e (f e)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := ScaleLimit.id_zero.const_mul (colK B)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h
    filter_upwards [hf.2,ScaleLimit.pos] with e hd he
    rw [Real.norm_eq_abs]
    exact den_close hB he (d_small hd) ⟨(terminal_lt hv).le,hv'⟩
  have he := ScaleLimit.id_zero.mul ((hden.div_const δ).log (one_div_ne_zero hδ.ne'))
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [regime B,hl,hf.2] with e r hh hd
  have hb := r.den_pos hB (d_small hd) ⟨(terminal_lt hv).le,hv'⟩
  have hh' := level_eq hδ hb t
  rw [hh,one_mul,mul_comm δ,← div_eq_iff hδ.ne'] at hh'
  have hD : 0 < |D B v e (f e)| :=
    pos_of_mul_pos_right ((div_pos hb hδ).trans_eq hh') (Real.exp_pos _).le
  rw [hh',Real.log_mul (Real.exp_ne_zero _) hD.ne',Real.log_exp,mul_add,
    mul_div_cancel₀ _ r.pos.ne',residual]

end Triple
end ReturnLaws
