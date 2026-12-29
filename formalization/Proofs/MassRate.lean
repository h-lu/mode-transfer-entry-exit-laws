module

public import Statement
public import Proofs.MassBalance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform upper bound for the logarithmic derivative and scaled rate -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem TailTest.majorize (ht : S.TailTest C x) (h : S.Stage) (hC : 0 < C) :
    S.integrand x ≤ Real.exp C*((S.D.n:ℝ)*S.D.p*|S.D.α|)*S.logWeight x*S.J x := by
  have hv := h.divisor_pos (zero_lt_one.trans_le ht.large)
  have he : 0 < S.estimate x := div_pos (S.integrand_pos _) hv
  have hj := h.J_pos x
  have hl := ht.log.trans (div_le_self hC.le (one_le_pow₀ ht.large))
  have ha : S.estimate x ≤ Real.exp C*S.J x := by
    have hh := Real.exp_le_exp.mpr (abs_le.mp hl).1
    rw [Real.exp_neg,Real.exp_log (div_pos hj he),inv_le_iff_one_le_mul₀ (Real.exp_pos _),
      div_mul_eq_mul_div,le_div_iff₀ he,one_mul,mul_comm] at hh
    exact hh
  have hn := mul_pos (mul_pos h.n_cast h.p_cast) (abs_pos.mpr h.α_ne)
  calc
    _ = S.estimate x * S.divisor x := (div_mul_cancel₀ _ hv.ne').symm
    _ ≤ (Real.exp C*S.J x)*((S.D.n:ℝ)*S.D.p*|S.D.α| * S.logWeight x) := by
      apply mul_le_mul ha _ hv.le (by positivity)
      apply mul_le_mul_of_nonneg_left _ hn.le
      exact le_add_of_nonneg_left zero_le_one
    _ = _ := by ring

namespace Stage
variable (h : S.Stage)
include h

theorem reflect (hn : Even S.D.n) (x : ℝ) : S.Jinf - S.J x = S.J (-x) := by
  have he := integral_add_compl (measurableSet_Iic (a := x)) (h.even_integral hn)
  have hr := integral_comp_neg_Iic (-x) S.integrand
  rw [neg_neg] at hr
  rw [compl_Iic,← hr] at he
  unfold Jinf J
  rw [← he,add_sub_cancel_left]
  simp_rw [h.integrand_left, h.integrand_even hn]

theorem rate_bound : ∃ L > 0, ∀ x, S.integrand x ≤ L*S.logWeight x*S.J x := by
  obtain ⟨C,hC,hl,hr⟩ := h.both_tails
  obtain ⟨a,ha⟩ := eventually_atBot.1 hl
  let A := Real.exp C*((S.D.n:ℝ)*S.D.p*|S.D.α|)
  have he : ∃ b, ∀ x ≥ b, S.integrand x ≤ max A (S.J 0)⁻¹*S.logWeight x*S.J x := by
    rcases Nat.even_or_odd S.D.n with hn|hn
    · refine ⟨0,fun x hx => ?_⟩
      have hu : S.integrand x ≤ 1 := by
        rw [h.integrand_even hn,Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.β_pos.le) (pow_nonneg hx _)
      have hj := h.J_pos 0
      calc
        _ ≤ 1 := hu
        _ = (S.J 0)⁻¹*1*S.J 0 := by rw [mul_one,inv_mul_cancel₀ hj.ne']
        _ ≤ _ := by
          have := S.logWeight_pos x
          gcongr
          · exact le_max_right _ _
          · exact S.logWeight_ge _
          · exact h.J_mono.monotone hx
    obtain ⟨b,hb⟩ := eventually_atTop.1 (hr hn)
    refine ⟨b,fun x hx => ((hb x hx).majorize h hC).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (S.logWeight_pos _).le) (h.J_pos _).le
  obtain ⟨b,hb⟩ := he
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((S.integrand_cont.div h.J_cont (fun _ => (h.J_pos _).ne')).continuousOn (s := Icc a b))
  let L := max (max A (S.J 0)⁻¹) M
  have hL := (le_max_right A (S.J 0)⁻¹).trans (le_max_left _ M)
  have hp : 0 < L := (inv_pos.mpr (h.J_pos 0)).trans_le hL
  refine ⟨L,hp,fun x => ?_⟩
  have up {u} (hu : u ≤ L) : u*S.logWeight x*S.J x ≤ L*S.logWeight x*S.J x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
      (S.logWeight_pos _).le) (h.J_pos _).le
  rcases le_total x a with hx|hx
  · exact ((ha _ hx).majorize h hC).trans
      (up ((le_max_left _ _).trans (le_max_left _ _)))
  rcases le_total b x with hy|hy
  · exact (hb _ hy).trans (up (le_max_left _ _))
  apply (div_le_iff₀ (h.J_pos _)).mp
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((hm x ⟨hx,hy⟩).trans ((le_max_right _ _).trans (le_mul_of_one_le_right hp.le
      (S.logWeight_ge _)))))

theorem weight_rescale (he : 0 < e) (t : ℝ) :
    e/S.w e * S.logWeight (t/S.w e) = S.w e^(S.D.n-1) + |t|^(S.D.n-1) := by
  have hw := S.w_pos he
  have hi : e/S.w e = S.w e^(S.D.n-1) := by
    rw [div_eq_iff hw.ne',← pow_succ,h.succ,h.w_pow he]
  rw [hi,logWeight,abs_div,abs_of_pos hw,div_pow,mul_add,mul_one,
    mul_div_cancel₀ _ (pow_ne_zero _ hw.ne')]

end Stage

def RateBound (S : Shot s) (L : ℝ) := ∀ x, S.integrand x ≤ L*S.logWeight x*S.J x

theorem Scale.rate_le (h : S.Scale e d) (hG : 0 < S.G e d)
    (hl : S.RateBound L) (hL : 0 < L) (ht : |t| ≤ B*S.length e d) :
    e*S.rate e d t ≤ L*S.logWeight B*S.mass e d t*S.length e d^(S.D.n-1) := by
  have he := h.eps
  have hw := S.w_pos he
  have hp := h.pos
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ht) hp
  have hm : 0 < S.mass e d t := mul_pos hG (h.stage.J_pos _)
  have h₁ : S.w e^(S.D.n-1) + |t|^(S.D.n-1) ≤ S.logWeight B*S.length e d^(S.D.n-1) := by
    rw [logWeight,abs_of_nonneg hb,add_mul,one_mul,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ hw.le h.inner _)
      (pow_le_pow_left₀ (abs_nonneg _) ht _)
  calc
    _ ≤ e*(S.G e d / S.w e * (L*S.logWeight (t/S.w e)*S.J (t/S.w e))) := by
      unfold rate
      gcongr
      exact hl _
    _ = L*S.mass e d t*(e/S.w e*S.logWeight (t/S.w e)) := by unfold mass; ring
    _ ≤ L*S.mass e d t*(S.logWeight B*S.length e d^(S.D.n-1)) := by
      rw [h.stage.weight_rescale he]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

end Shot
end ReturnLaws
