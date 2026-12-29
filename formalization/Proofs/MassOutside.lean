module

public import Statement
public import Proofs.MassRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exclusion of the far tails at the logarithmic localization scale -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def allowanceTail (S : Shot s) := 2/((S.D.n:ℝ)*S.D.p*|S.D.α|)
structure Cut (S : Shot s) (B : ℝ) : Prop where
  stage : S.Stage
  large : 1 ≤ B
  decay : 2 ≤ |S.D.α| * B^S.D.n
  tail : ∀ z ≥ B, S.J (-z) ≤ S.allowanceTail*S.integrand (-z)

theorem Stage.cuts (h : S.Stage) : ∀ᶠ B in atTop, S.Cut B := by
  obtain ⟨C,_,hl⟩ := h.left_tail
  obtain ⟨a,ha⟩ := eventually_atBot.1 hl
  have hv := abs_pos.mpr h.α_ne
  have hn := mul_pos (mul_pos h.n_cast h.p_cast) hv
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2/|S.D.α|),
    eventually_ge_atTop (-a)] with B hB hb he
  refine ⟨h,hB,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ hv]
    exact hb.trans (le_self_pow₀ hB h.n_pos.ne')
  intro z hz
  have hu := ha (-z) (neg_le.mp (he.trans hz))
  have hp := one_le_pow₀ (n := S.D.n-1) hu.large
  apply hu.bound.trans
  rw [estimate,allowanceTail,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  exact div_le_div_of_nonneg_left (S.integrand_pos _).le hn (le_mul_of_one_le_right hn.le hp)

theorem Cut.pos (h : S.Cut B) : 0 < B := one_pos.trans_le h.large
theorem Stage.allowance_pos (h : S.Stage) : 0 < S.allowanceTail :=
  div_pos two_pos (mul_pos (mul_pos h.n_cast h.p_cast) (abs_pos.mpr h.α_ne))

namespace Scale
variable (h : S.Scale e d)
include h

theorem suppression (hb : S.Cut B) (hx : B*S.length e d ≤ x) :
    2*(logScale e + |Real.log d|) ≤ |S.D.α| *x^S.D.n/e := by
  have he := h.eps
  have hl := h.pos
  have hB := hb.pos
  apply (le_div_iff₀ he).mpr
  calc
    _ = 2*S.length e d^S.D.n := by rw [h.eq]; ring
    _ ≤ |S.D.α| *B^S.D.n*S.length e d^S.D.n :=
      mul_le_mul_of_nonneg_right hb.decay (by positivity)
    _ ≤ _ := by rw [mul_assoc,← mul_pow]; gcongr

theorem quadratic (hd : 0 < d) (hb : S.Cut B) (hx : B*S.length e d ≤ x) :
    d * Real.exp (-|S.D.α| *x^S.D.n/e) ≤ e^2 := by
  have he := h.eps
  have hv := h.suppression hb hx
  rw [logScale_eq] at hv
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul hd.ne'
    (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,neg_mul,neg_div]
  push_cast
  linarith only [hv,le_abs_self (Real.log d),abs_nonneg (Real.log d)]

theorem gain (hd : 0 < d) (hb : S.Cut B) (hn : Odd S.D.n) :
    1 ≤ d * Real.exp (S.D.α*(B*S.length e d)^S.D.n/e) := by
  rw [h.stage.odd_sign hn,← Real.log_le_log_iff one_pos (by positivity),Real.log_one,
    Real.log_mul hd.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [h.suppression hb le_rfl,h.log,neg_le_abs (Real.log d),abs_nonneg (Real.log d)]

theorem rate_small (hd : 0 < d) (hc : 0 < S.D.c) (hb : S.Cut B)
    (ht : t ≤ -(B*S.length e d) ∨ Even S.D.n ∧ B*S.length e d ≤ t) :
    S.rate e d t ≤ S.factor*e := by
  have he := h.eps
  have hp := h.stage.factor_pos hc
  have hm : d * Real.exp (S.D.α*t^S.D.n/e) ≤ e^2 := by
    rcases ht with ht|⟨hn,ht⟩
    · have ha := h.quadratic hd hb (le_neg.mpr ht)
      rwa [show S.D.α*t^S.D.n = -|S.D.α| *(-t)^S.D.n by
        rw [← h.stage.neg_sign,mul_comm _ S.D.α,mul_assoc,← mul_pow,neg_one_mul,neg_neg]]
    rw [h.stage.even_sign hn]
    exact h.quadratic hd hb ht
  have hu : e^2 ≤ 1 := pow_le_one₀ he.le h.unit
  rw [h.stage.rate_eq he]
  calc
    _ ≤ S.factor/e * e^2 := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) (hm.trans hu) h.stage.p_pos.ne' |>.trans hm) (by positivity)
    _ = _ := by field_simp

end Scale

def edge (S : Shot s) := S.allowanceTail*S.factor

theorem Stage.edge_pos (h : S.Stage) (hc : 0 < S.D.c) : 0 < S.edge :=
  mul_pos h.allowance_pos (h.factor_pos hc)

namespace Scale
variable (h : S.Scale e d)
include h

theorem mass_edge (hd : 0 < d) (hc : 0 < S.D.c) (hb : S.Cut B) :
    S.mass e d (-(B*S.length e d)) ≤ S.edge*e := by
  have he := h.eps
  have hw := S.w_pos he
  have hG := h.stage.G_pos hc he hd
  have ha := h.stage.allowance_pos
  have hi := h.stage.factor_pos hc
  have hz : B ≤ B*S.length e d/S.w e :=
    (le_div_iff₀ hw).mpr (mul_le_mul_of_nonneg_left h.inner hb.pos.le)
  calc
    _ ≤ S.G e d*(S.allowanceTail*S.integrand (-(B*S.length e d/S.w e))) := by
      rw [mass,neg_div]
      exact mul_le_mul_of_nonneg_left (hb.tail _ hz) hG.le
    _ = S.allowanceTail * (S.w e * S.rate e d (-(B*S.length e d))) := by
      rw [rate,neg_div]; field_simp
    _ ≤ S.allowanceTail * (1 * (S.factor*e)) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply mul_le_mul_of_nonneg _ _ hw.le (by positivity)
      · exact h.inner.trans h.small
      · exact h.rate_small hd hc hb (.inl le_rfl)
    _ = _ := by unfold edge; ring

theorem mass_rest (hd : 0 < d) (hc : 0 < S.D.c) (hb : S.Cut B) (hn : Even S.D.n) :
    S.G e d*S.Jinf - S.mass e d (B*S.length e d) ≤ S.edge*e := by
  rw [mass,← mul_sub,h.stage.reflect hn,← neg_div]
  exact h.mass_edge hd hc hb

theorem odd_rate (hd : 0 < d) (hc : 0 < S.D.c) (hb : S.Cut B) (hn : Odd S.D.n) :
    S.factor ≤ e*S.rate e d (B*S.length e d) := by
  have he := h.eps
  rw [h.stage.rate_eq he,← mul_assoc,mul_div_cancel₀ _ he.ne']
  exact le_mul_of_one_le_right (h.stage.factor_pos hc).le (one_le_pow₀ (h.gain hd hb hn))

end Scale
end Shot
end ReturnLaws
