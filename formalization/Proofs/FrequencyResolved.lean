module

public import Statement
public import Proofs.FrequencyTwo

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Selection when the two-term error is small relative to the complex sum -/

theorem relative_log {E : Type} [NormedAddCommGroup E] {z w : E} {t : ℝ}
    (hw : 0 < ‖w‖) (ht : t ≤ 1/2) (h : ‖z-w‖ ≤ t*‖w‖) :
    ‖w‖/2 ≤ ‖z‖ ∧ |Real.log ‖z‖ - Real.log ‖w‖| ≤ 2*t := by
  have h₀ := (abs_norm_sub_norm_le z w).trans h
  have h₁ : ‖w‖/2 ≤ ‖z‖ := by
    linarith only [(abs_le.mp h₀).1,mul_le_mul_of_nonneg_right ht hw.le]
  refine ⟨h₁,?_⟩
  have hz : 0 < ‖z‖ := by linarith
  rw [← Real.log_div hz.ne' hw.ne']
  refine (ScaleLimit.log_near ht ?_).2
  rw [div_sub_one hw.ne',abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact h₀

theorem root_error {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    |x - Real.sqrt y| ≤ |x^2 - y| := by
  calc
    _ ≤ |x - Real.sqrt y| * |x + Real.sqrt y| :=
      le_mul_of_one_le_right (abs_nonneg _) ((show 1 ≤ x + Real.sqrt y by
        linarith [Real.sqrt_nonneg y]).trans (le_abs_self _))
    _ = _ := by rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt hy]

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
variable {C K ξ c : ℝ} {R : ℝ → Set ℝ}

theorem observation_small (he : 0 < e) (hv : ν ∈ band) (hy : ‖D.Y e ν 4‖ ≤ 1) :
    ‖D.scaled e ν 4 1‖ ≤ Real.exp (-1/e) := by
  have h₁ : ‖D.Y e ν 4 1‖ ≤ 1 := by
    apply le_trans _ hy
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [planes_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [scaled_norm D he]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le h₁).trans
  rw [Real.exp_le_exp,← div_div]
  apply div_le_div_of_nonneg_right _ he.le
  nlinarith [hv.1,hv.2]

structure Dominance (D : Oscillator) (e ν C : ℝ) : Prop extends RootRegime e where
  expansion : D.TwoTerms e ν C
  positive : 0 < C
  nonzero : 0 < D.ratio e ν
  bound : e*logScale e / D.ratio e ν ≤ 1
  tiny : C*(e*logScale e / D.ratio e ν) ≤ 1/10

namespace Dominance
variable (h : D.Dominance e ν C)
include h

theorem main : 0 < ‖D.P e ν‖ :=
  (mul_pos h.nonzero h.expansion.1).trans_eq (D.ratio_mul h.expansion.1)

theorem scale : e ≤ D.ratio e ν :=
  h.le_log.trans ((div_le_one h.nonzero).mp h.bound)

theorem relative :
    ‖D.P e ν‖ / 2 ≤ ‖D.scaled e ν 4 1‖ ∧
    |Real.log ‖D.scaled e ν 4 1‖ - Real.log ‖D.P e ν‖| ≤
      2 * (C * (e*logScale e / D.ratio e ν)) := by
  refine relative_log h.main (by linarith only [h.tiny]) ?_
  apply (h.expansion.2 4 (by constructor <;> norm_num)).2.trans
  rw [← D.ratio_mul h.expansion.1]
  exact le_of_eq (by have := h.nonzero; field_simp)

theorem observed (hv : ν ∈ band) (hc : 0 < c) (hs : c*rawScale e ν ≤ D.N₀ e ν)
    (he : 2/c * Real.exp (-1/e) < e^2) : 1 < ‖D.Y e ν 4‖ := by
  by_contra! hh
  have h₀ := h.relative.1.trans (observation_small h.pos hv hh)
  have h₁ := h.le_root.trans (le_raw h.pos ν)
  have h₂ := (mul_le_mul h.scale ((mul_le_mul_of_nonneg_left h₁ hc.le).trans hs)
    (mul_pos hc h.pos).le h.nonzero.le).trans_eq (D.ratio_mul h.expansion.1)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at he
  linarith only [he,h₀,h₂]

theorem selection (ht : D.Test e ν C ξ) (hy : 1 < ‖D.Y e ν 4‖) :
    D.Selection e ν (5*C) := by
  obtain ⟨_,_,_,_,_,hh,_,hb⟩ := ht
  obtain ⟨x,hx⟩ := hh.mpr hy.le
  obtain ⟨hl,hd,_,hp,htime⟩ := hb x hx
  have hx' : x < 4 := hx.1.lt_of_ne (fun heq => by
    have hm := hx.2.2.2.1
    rw [heq] at hm
    exact hy.ne' hm)
  let R := 5+ν^2-2*e*Real.log ‖D.P e ν‖
  let t := e*logScale e / D.ratio e ν
  have he := h.pos
  have hc := h.positive
  have ht₁ : e ≤ t :=
    h.le_log.trans (le_div_self (mul_pos he h.log_pos).le h.nonzero (D.ratio_le h.expansion.1))
  have ht₂ : C*t ≤ 1/10 := h.tiny
  have h₁ := mul_le_mul_of_nonneg_left ht₁ (mul_pos hc he).le
  have ha := abs_le.mp h.relative.2
  have h₂ := mul_le_mul_of_nonneg_left ha.1 he.le
  have h₃ := mul_le_mul_of_nonneg_left ha.2 he.le
  have hb' : |x^2 - R| ≤ 5*e*(C*t) := by
    change |x^2 - (5+ν^2-2*e*Real.log ‖D.P e ν‖)| ≤ 5*e*(C*(e*logScale e / D.ratio e ν))
    unfold t at h₁
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,(abs_le.mp hp).1,(abs_le.mp hp).2]
  have hr : 0 < R := by
    nlinarith only [(abs_le.mp hb').2,mul_le_mul_of_nonneg_left ht₂ he.le,h.le_root,h.small,hl]
  refine ⟨norm_pos_iff.mp h.main,hr,x,⟨hl,hx'⟩,hx,hd,?_,htime⟩
  exact ((root_error (by linarith only [hl] : 1 ≤ x) hr.le).trans hb').trans_eq
    (by unfold t; ring)

end Dominance

theorem Analytic.selection (h : D.Analytic) :
    ∃ K > 0, ∀ R, D.Resolved R → Small fun e =>
      ∀ ν ∈ band ∩ R e, D.Selection e ν K := by
  obtain ⟨C,hC,ξ,_,hu⟩ := h.uniform
  obtain ⟨c,hc,B,_,hs⟩ := h.samples
  refine ⟨5*C,by positivity,?_⟩
  intro R hr
  filter_upwards [hu,hr (min 1 (1/10/C)) (by positivity),root_regime,
    ScaleLimit.exponential (ξ := 1) one_pos (2/c) (2:ℕ)] with e hh ht r hd
  intro ν hv
  obtain ⟨ht',ha⟩ := hh _ hv.1
  obtain ⟨hp,hb⟩ := ht ν hv
  have h₀ : D.Dominance e ν C := ⟨r,ha,hC,hp,(lt_min_iff.mp hb).1.le,
    by rw [mul_comm]; exact ((lt_div_iff₀ hC).mp (lt_min_iff.mp hb).2).le⟩
  exact h₀.selection ht' (h₀.observed hv.1 hc (hs.scale r.pos hv.1).1
    (by simpa only [Real.rpow_natCast] using hd))

end Oscillator
end ReturnLaws
