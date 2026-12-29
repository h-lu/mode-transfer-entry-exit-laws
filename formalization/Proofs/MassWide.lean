module

public import Statement
public import Proofs.MassRegimes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Critical mass and the two reference heights of the enlarged experiment -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def enlarged (ω₀ : ℝ → ℝ) (e : ℝ) := ω₀ e + 2*e*logScale e

theorem IntervalLaw.critical (h : S.IntervalLaw T (enlarged ω₀) C ξ K L B)
    (hn : Even S.D.n) : S.CriticalTail T ω₀ := by
  intro E D t he hh hm
  have hi : Tendsto (fun i => (E i,D i)) atTop (heights (enlarged ω₀)) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr he,tendsto_principal.mpr (hh.mono fun _ hi => hi.1)⟩
  have hp := h.stage.Jinf_pos hn
  have hv := ((h.stage.E_tendsto h.allowance).comp hi).const_mul (S.accuracy C K L B)
  rw [mul_zero] at hv
  have hv' := (tendsto_const_nhds (x := (1:ℝ))).sub hv
  rw [sub_zero] at hv'
  refine tendsto_atTop.mpr fun z => ?_
  have hz := hm.mul_const (S.J z/S.Jinf)
  rw [one_mul] at hz
  filter_upwards [hh,hi.eventually h.uniform,hz.eventually_lt hv'
    ((div_lt_one hp).mpr (h.stage.J_lt hn z))] with i hhit hy hlt
  have hl := (abs_le.mp (hy.toBand.hit_mass hhit.2.2 (.inl hn))).1
  have ha : S.G (E i) (D i)*S.J z < 1 - S.accuracy C K L B*S.E (E i) (D i) := by
    simpa only [Function.comp_apply,mul_assoc,mul_div_cancel₀ _ hp.ne'] using hlt
  apply h.stage.J_mono.le_iff_le.mp
  apply le_of_mul_le_mul_left _ hy.sample.parameter
  unfold mass at hl
  linarith only [ha,hl]

theorem wide_iff (ω₀ : ℝ → ℝ) (he : 0 < e) :
    Wide ω₀ e d ↔ d ∈ Icc (Real.exp (-(enlarged ω₀ e)/e)) (Real.exp (enlarged ω₀ e/e)) := by
  refine ⟨fun h => Allowance.sandwich he h.1 h.2,fun h => ?_⟩
  have hd := (Real.exp_pos _).trans_le h.1
  obtain ⟨hl,hu⟩ := h
  rw [← Real.le_log_iff_exp_le hd,div_le_iff₀ he,mul_comm] at hl
  rw [← Real.log_le_iff_le_exp hd,le_div_iff₀ he,mul_comm] at hu
  exact ⟨hd,abs_le.mpr ⟨hl,hu⟩⟩

theorem base_wide (he : 0 < e) (hω : 0 ≤ ω₀ e) (hs : e ≤ 1) :
    e^2 ≤ 1/e^2 ∧ ∀ d ∈ Icc (e^2) (1/e^2), Wide ω₀ e d := by
  have hp : 0 < e^2 := by positivity
  have hl := pow_le_one₀ he.le hs (n := 2)
  refine ⟨hl.trans (one_le_div hp |>.mpr hl),?_⟩
  intro d hd
  have hu := hp.trans_le hd.1
  have h₁ := Real.log_le_log hp hd.1
  have h₂ := Real.log_le_log hu hd.2
  rw [Real.log_pow] at h₁
  rw [one_div,Real.log_inv,Real.log_pow] at h₂
  push_cast at h₁ h₂
  refine ⟨hu,abs_le.mpr ?_⟩
  simp only [logScale_eq]
  constructor <;> linarith only [hω,mul_le_mul_of_nonneg_left h₁ he.le,
    mul_le_mul_of_nonneg_left h₂ he.le]

theorem Prepared.low (h : S.Prepared T e (e^2) C ξ K L B)
    (hn : Even S.D.n) (hb : S.factor*S.Jinf*e < 1/2) : S.NoHit e (e^2) T := by
  have he := h.sample.eps
  have hf := h.sample.stage.factor_pos h.sample.feedback
  have hi := h.sample.stage.Jinf_pos hn
  have hd := pow_le_one₀ he.le h.scale.unit (n := 2)
  have hw := h.scale.inner.trans h.scale.small
  have hg : S.G e (e^2) ≤ S.factor*e := by
    rw [G,div_le_iff₀ he]
    change S.factor * (e^2)^S.D.p * S.w e ≤ _
    rw [mul_assoc S.factor e,← sq]
    exact (mul_le_of_le_one_right (by positivity) hw).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) hd h.sample.stage.p_pos.ne')
        hf.le)
  apply h.under hn
  linarith only [h.accurate,hb,mul_le_mul_of_nonneg_right hg hi.le]

theorem Prepared.high (h : S.Prepared T e (1/e^2) C ξ K L B)
    (hb : 2*e < S.factor*S.J 0) : ∃ t < 0, S.Hit e (1/e^2) t := by
  have he := h.sample.eps
  have hf := h.sample.stage.factor_pos h.sample.feedback
  have hw := S.w_pos he
  have hj := h.sample.stage.J_pos 0
  have hu := h.scale.inner.trans h.scale.small
  have ha : e ≤ S.w e := (h.sample.stage.w_pow he).symm.le.trans
    (pow_le_of_le_one hw.le hu h.sample.stage.n_pos.ne')
  have hd : 1 ≤ 1/e^2 := (one_le_div (by positivity : 0 < e^2)).mpr (pow_le_one₀ he.le h.scale.unit)
  have hg : S.factor ≤ S.G e (1/e^2) * e := by
    rw [G,div_mul_cancel₀ _ he.ne']
    change S.factor ≤ S.factor*(1/e^2)^S.D.p*S.w e
    rw [mul_assoc]
    apply le_mul_of_one_le_right hf.le
    calc
      _ ≤ 1/e^2 * e := by
        rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
        exact pow_le_of_le_one he.le h.scale.unit (by decide)
      _ ≤ _ := mul_le_mul (le_self_pow₀ hd h.sample.stage.p_pos.ne') ha he.le (by positivity)
  obtain ⟨u,hu⟩ := h.sample.cone.2.1
  have hu' : u < 0 := by
    by_contra! hz
    have hx := h.toBand.mem (t := 0) (by rw [abs_zero]; exact h.toBand.width.le)
    have ho := h.toBand.stock_range hu ⟨hx.1,hz⟩
    have hm := (abs_le.mp (h.toBand.through hu ⟨hx.1,hz⟩ (.inr h.toBand.width.le))).2
    rw [mass,zero_div] at hm
    have hh := h.accurate
    rw [accuracy,add_mul] at hh
    have hd' : S.G e (1/e^2)*S.J 0 < 2 := by
      linarith only [hh,ho.1,hm,mul_pos h.toBand.hitResidual_pos h.scale.E_pos]
    linarith only [mul_lt_mul_of_pos_right hd' he,hb,mul_le_mul_of_nonneg_right hg hj.le]
  exact ⟨u,hu',hu.resolve_right (fun hh => by linarith only [hu',hh.1,h.sample.stage.length])⟩

end Shot
end ReturnLaws
