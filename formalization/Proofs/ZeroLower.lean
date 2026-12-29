module

public import Statement
public import Proofs.ZeroClassify

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Lower bound for the set of limiting sections -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}

theorem Coord.detuning (h : Coord j x e ν) :
    ν^2 - 4 - e*logScale e = 2*x.re*e := by
  have he := h.1
  rw [h.2.2.1,logScale]
  field_simp

namespace Atlas

theorem scale_log : Tendsto (fun e => e*logScale e) (𝓝[>] 0) (𝓝 0) := by
  simpa only [logScale_eq,mul_neg,neg_zero] using ScaleLimit.log_small.neg

theorem test_bound (ht : D.TwoTerms e ν C) (he : C*(e*logScale e) ≤ 1) :
    ‖D.scaled e ν 4 1‖ ≤ 2*D.N₀ e ν := by
  have hh := (ht.2 4 (by constructor <;> norm_num)).2
  have h₁ : ‖D.P e ν‖ ≤ D.N₀ e ν := norm_add_le _ _
  linarith only [h₁,norm_le_norm_add_norm_sub' (D.scaled e ν 4 1) (D.P e ν),
    hh,mul_le_mul_of_nonneg_right he ht.1.le]

theorem bounded_output (hD : D.Analytic) (L : ℝ) :
    Small fun e => ∀ ν ∈ band, ν^2 - 4 - e*logScale e ≤ L*e → ‖D.scaled e ν 4 1‖ ≤ 1 := by
  obtain ⟨C,_,ξ,_,ht⟩ := hD.uniform
  obtain ⟨_,_,K,hK,hs⟩ := hD.samples
  filter_upwards [ht,root_regime,(scale_log.const_mul C).eventually_lt_const (by simp : C*0 < 1),
    (length_small 1).eventually_lt_const
      (show 0 < 1/(2*K*(1+Real.exp (L/2))) by positivity)] with e ht' r₀ he hl
  intro ν hv h
  obtain ⟨j,x,_,hq⟩ := representative 0 r₀.pos hv
  have hx : x.re ≤ L/2 := by
    rw [hq.detuning] at h
    linarith only [le_of_mul_le_mul_right h r₀.pos]
  apply (test_bound (ht' _ hv).2 he.le).trans
  apply (mul_le_mul_of_nonneg_left (hs.scale r₀.pos hv).2 (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [rawScale,hq.norm_incident]
  rw [root_scale,lt_div_iff₀ (by positivity)] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (show 0 ≤ K*Real.sqrt e by positivity)]

theorem limits_le (hD : D.Analytic) : D.Limits ⊆ Icc 3 4 := by
  rintro b ⟨E,V,X,he,hx,hh,ho⟩
  have he' := ScaleLimit.id_zero.comp he
  have h₁ := (ho.trans_tendsto he').add (scale_log.comp he)
  have hv : Tendsto (fun i => (V i)^2) atTop (𝓝 4) := by
    have h₂ := h₁.add_const 4
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h₂
  obtain ⟨C,_,ξ,_,ht⟩ := hD.uniform
  obtain ⟨L,hb⟩ := Asymptotics.isBigO_iff.mp ho
  have hl : ∀ᶠ i in atTop, 2 < X i ∧ 5+(V i)^2-C*(E i)^2 ≤ (X i)^2 := by
    filter_upwards [hh,he.eventually ht,he.eventually (bounded_output hD L),
      he.eventually ScaleLimit.pos,hb] with i hi ht' hs hp hd
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at hd
    have hu := hs _ hi.1 ((le_abs_self _).trans hd)
    obtain ⟨h₂,_,hn,hx',_⟩ := (ht' _ hi.1).1.2.2.2.2.2.2.2 _ hi.2
    have hg := Real.log_nonpos (norm_nonneg _) hu
    exact ⟨h₂,by linarith only [(abs_le.mp hx').1,mul_nonpos_of_nonneg_of_nonpos hp.le hg]⟩
  have hx' := le_of_tendsto_of_tendsto ((hv.const_add 5).sub ((he'.pow 2).const_mul C))
    (hx.pow 2) (hl.mono fun _ hi => hi.2)
  have hx₀ : 2 ≤ b := ge_of_tendsto hx (hl.mono fun _ hi => hi.1.le)
  exact ⟨by nlinarith,le_of_tendsto hx (hh.mono fun _ hi => hi.2.1)⟩

end Atlas
end Oscillator
end ReturnLaws
