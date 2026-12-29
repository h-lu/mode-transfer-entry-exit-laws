module

public import Statement
public import Proofs.ZeroCenter

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Localization from the global absolute expansion -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
variable {u v : Parameter} {d b c : ℂ}

def rate (j : ℤ) := Real.log j / j

theorem one_over : Tendsto (fun j : ℤ => 1/(j:ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simp only [one_div]
    exact
      (tendsto_intCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  · filter_upwards [eventually_gt_atTop (0:ℤ)] with j hj
    exact one_div_pos.mpr (by exact_mod_cast hj)

theorem rate_small : Tendsto rate atTop (𝓝 0) := by
  have h := ScaleLimit.log_small.neg.comp one_over
  unfold rate
  simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using h

theorem rate_bound : ∀ᶠ j : ℤ in atTop, 0 < (j:ℝ) ∧ 1/(j:ℝ) ≤ rate j := by
  filter_upwards [eventually_gt_atTop (0:ℤ),(Real.tendsto_log_atTop.comp
    (tendsto_intCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with j hj hl
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  exact ⟨hp,div_le_div_of_nonneg_right hl hp.le⟩

theorem scaled_small (hD : D.Analytic) :
    Small fun e => ∀ ν ∈ band, ‖D.scaled e ν 4 1‖ ≤ Real.exp (-1/e) →
      3*‖D.P e ν‖ ≤ D.N₀ e ν := by
  obtain ⟨c,hc,K,_,hs⟩ := hD.samples
  obtain ⟨C,hC,ξ,_,ht⟩ := hD.uniform
  filter_upwards [root_regime,ht,ScaleLimit.linear one_pos (6/c),
    (length_small 1).eventually_lt_const (show 0 < 1/(6*C) by positivity)] with e r h he hl
  intro ν hv hy
  rw [root_scale,lt_div_iff₀ (by positivity)] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at he
  have hp := (hs.scale r.pos hv).1
  have hr := r.le_root.trans (le_raw r.pos ν)
  have hu : 6 * ‖D.scaled e ν 4 1‖ ≤ D.N₀ e ν := by
    linarith only [he,hy,hp,mul_le_mul_of_nonneg_left hr hc.le]
  have hh := (h ν hv).2
  have hw := (hh.2 4 (by constructor <;> norm_num)).2
  have hh' : 6*C*e*logScale e ≤ 1 := by
    rw [mul_assoc]
    linarith only [hl,mul_le_mul_of_nonneg_left r.log_root (show 0 ≤ 6*C by positivity)]
  linarith only [norm_le_norm_add_norm_sub (D.scaled e ν 4 1) (D.P e ν),hu,hw,
    mul_le_mul_of_nonneg_right hh' hh.1.le]

theorem compare {a b : ℂ} (h : 3*‖a+b‖ ≤ ‖a‖ + ‖b‖) :
    ‖a‖ ≤ 2*‖b‖ ∧ ‖b‖ ≤ 2*‖a‖ := by
  have hh := abs_norm_sub_norm_le a (-b)
  rw [sub_neg_eq_add,norm_neg,abs_le] at hh
  constructor <;> linarith only [h,hh.1,hh.2]

theorem real_bound (hD : D.Analytic) :
    ∃ L > 0, Small fun e => ∀ ν j x, Coord j x e ν →
      ‖D.scaled e ν 4 1‖ ≤ Real.exp (-1/e) → |x.re| ≤ L := by
  obtain ⟨c,hc,K,hK,hs⟩ := hD.samples
  let L := |Real.log (c/(2*K))|+|Real.log (2*K/c)|+1
  refine ⟨L,by unfold L; positivity,?_⟩
  filter_upwards [scaled_small hD] with e h
  intro ν j x hq hy
  have he := hq.1
  have hv := hq.2.1
  obtain ⟨h₁,h₂⟩ := compare (a := D.P₁ e ν) (b := D.P₂ e ν) (h ν hv hy)
  rw [(D.sizes he ν).1,(D.sizes he ν).2,hq.norm_incident] at h₁ h₂
  have hh := Real.sqrt_pos.mpr he
  obtain ⟨ha,hb⟩ := hs ν hv
  have hlo : c/(2*K) ≤ Real.exp x.re := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hh
    linarith only [h₁,mul_le_mul_of_nonneg_right ha.1 hh.le,
      mul_le_mul_of_nonneg_right hb.2 (mul_pos hh (Real.exp_pos x.re)).le]
  have hhi : Real.exp x.re ≤ 2*K/c := by
    rw [le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ hh
    linarith only [h₂,mul_le_mul_of_nonneg_right ha.2 hh.le,
      mul_le_mul_of_nonneg_right hb.1 (mul_pos hh (Real.exp_pos x.re)).le]
  rw [← Real.log_le_iff_le_exp (by positivity)] at hlo
  rw [← Real.le_log_iff_exp_le (by positivity)] at hhi
  rw [abs_le]
  unfold L
  constructor
  · linarith only [hlo,neg_le_abs (Real.log (c/(2*K))),abs_nonneg (Real.log (2*K/c))]
  · linarith only [hhi,le_abs_self (Real.log (2*K/c)),abs_nonneg (Real.log (c/(2*K)))]

theorem bounded (hD : D.Analytic) (w : ℂ) :
    ∃ L > 0, Small fun e => ∀ ν j x, Strip w x → Coord j x e ν →
      ‖D.scaled e ν 4 1‖ ≤ Real.exp (-1/e) → x ∈ closedBall (0:ℂ) L := by
  obtain ⟨L,hL,h⟩ := real_bound hD
  refine ⟨L+Real.pi+|w.im|,by positivity,?_⟩
  filter_upwards [h] with e he
  intro ν j x hx hq hy
  rw [mem_closedBall,dist_zero_right]
  apply (norm_le_abs_re_add_abs_im x).trans
  linarith only [he ν j x hq hy,abs_sub_abs_le_abs_sub x.im w.im,strip_le hx]

theorem large_index (L : ℝ) (J : ℤ) :
    Small fun e => ∀ ν j x, x ∈ closedBall (0:ℂ) L → Coord j x e ν → J ≤ j := by
  filter_upwards [logScale_tendsto.eventually (eventually_ge_atTop (2*L)),
    ScaleLimit.mul_small (Real.pi*J+L/2) one_pos] with e hl he
  intro ν j x hx hq
  have hp := hq.1
  rw [mem_closedBall,dist_zero_right] at hx
  have hv : 1 ≤ ν := by
    have hn : 0 ≤ ν^2-4 := by
      apply nonneg_of_mul_nonneg_left _ (one_div_pos.mpr hp)
      unfold logScale at hl
      linarith only [hl,hq.2.2.1,neg_le_abs x.re,abs_re_le_norm x,hx]
    nlinarith only [hn,hq.2.1.1]
  have ha := hq.a_eq
  rw [abscissa] at ha
  rw [← lt_div_iff₀ hp] at he
  have hj : (J:ℝ) ≤ j := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [ha,he,hx,im_le_norm x,mul_le_mul_of_nonneg_right hv (one_div_pos.mpr hp).le]
  exact_mod_cast hj

theorem rem_small (hD : D.HolomorphicOnZone) (hL : 0 < L) (hδ : 0 < δ) :
    ∀ᶠ j : ℤ in atTop, ∀ x ∈ closedBall (0:ℂ) L, ‖remainder D j x‖ < δ := by
  obtain ⟨C,_,h⟩ := parameter_law hD L hL 0
  filter_upwards [h,(rate_small.const_mul C).eventually_lt_const (by simpa : C*0 < δ)]
    with j hj hr
  intro x hx
  have hh := ((hj.2.2.2 x hx).2.2.2 0 le_rfl).2
  rw [norm_iteratedFDeriv_zero] at hh
  exact hh.trans_lt (by rw [mul_div_assoc]; exact hr)

theorem small_mode (hδ : 0 < δ) :
    Small fun e => ∀ ν j x, Coord j x e ν → ∀ D : Oscillator,
      ‖D.scaled e ν 4 1‖ ≤ Real.exp (-1/e) → ‖part D j 1 x‖ < δ := by
  filter_upwards [ScaleLimit.linear one_pos 1,(length_small 1).eventually_lt_const hδ]
    with e h he
  intro ν j x hq D hy
  rw [root_scale] at he
  rw [one_mul] at h
  have hp := hq.1
  have hh := Real.sqrt_pos.mpr hp
  unfold part rescaled
  rw [hq.params]
  dsimp only
  rw [PiLp.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),sqrt_recip,
    one_div,inv_mul_lt_iff₀ hh]
  exact (hy.trans h).trans_lt
    ((Real.mul_self_sqrt hp.le).symm.trans_lt (mul_lt_mul_of_pos_left he hh))

theorem localization (hD : D.Analytic) (hw : D.Center w) (hδ : 0 < δ) :
    Small fun e => ∀ ν j x, Strip w x → Coord j x e ν →
      ‖D.scaled e ν 4 1‖ ≤ Real.exp (-1/e) → dist x w < δ := by
  obtain ⟨L,hL,hb⟩ := bounded hD w
  obtain ⟨r,hr,hs⟩ := separation hD hw hδ L
  obtain ⟨J,hj⟩ := eventually_atTop.1 (rem_small hD.holomorphic hL (half_pos hr))
  filter_upwards [hb,large_index L J,small_mode (half_pos hr)] with e h₁ h₂ h₃
  intro ν j x hx hq hy
  have hh := h₁ ν j x hx hq hy
  apply hs x hh hx
  have hm := h₃ ν j x hq D hy
  have hn := hj j (h₂ ν j x hh hq) x hh
  have ha := norm_le_norm_add_norm_sub (part D j 1 x) (lead D x)
  rw [part_eq,add_sub_cancel_left] at ha
  rw [part_eq] at hm
  linarith only [ha,hm,hn]

end Atlas
end Oscillator
end ReturnLaws
