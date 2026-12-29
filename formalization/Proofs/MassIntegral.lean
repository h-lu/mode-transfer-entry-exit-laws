module

public import Statement
public import Proofs.MassSample

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Range of the cumulative contact integral for every contact order -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def β (D : Feedback s) := (D.p:ℝ) * |D.α|

theorem integrand_pos (S : Shot s) (z : ℝ) : 0 < S.integrand z := Real.exp_pos _
theorem integrand_cont (S : Shot s) : Continuous S.integrand := by unfold integrand; fun_prop
theorem J_left (S : Shot s) : Tendsto S.J atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id

namespace Stage
variable (h : S.Stage)
include h

theorem n_pos : 0 < S.D.n := lt_of_lt_of_le (by decide : 0 < 2) h.regular.order
theorem p_pos : 0 < S.D.p := h.admissible.order
theorem n_cast : 0 < (S.D.n:ℝ) := Nat.cast_pos.mpr h.n_pos
theorem p_cast : 0 < (S.D.p:ℝ) := Nat.cast_pos.mpr h.p_pos
theorem n_large : 2 ≤ (S.D.n:ℝ) := by exact_mod_cast h.regular.order
theorem α_ne : S.D.α ≠ 0 := h.regular.leading
theorem β_pos : 0 < β S.D := mul_pos h.p_cast (abs_pos.mpr h.α_ne)

theorem neg_sign : (-1:ℝ)^S.D.n * S.D.α = -|S.D.α| := by
  have ht := congrArg Neg.neg (abs_of_neg (show (-1:ℝ)^S.D.n*S.D.α < 0 from h.regular.sign))
  simpa only [neg_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using ht.symm

theorem even_sign (hn : Even S.D.n) : S.D.α = -|S.D.α| := by
  simpa only [hn.neg_one_pow,one_mul] using h.neg_sign

theorem odd_sign (hn : Odd S.D.n) : S.D.α = |S.D.α| := by
  simpa only [hn.neg_one_pow,neg_one_mul,neg_inj] using h.neg_sign

theorem integrand_left (z : ℝ) : S.integrand (-z) = Real.exp (-β S.D * z^S.D.n) := by
  rw [integrand,show -z = -1*z by ring,mul_pow]
  congr 1
  unfold β
  linear_combination S.D.p * z^S.D.n * h.neg_sign

theorem integrand_even (hn : Even S.D.n) (z : ℝ) :
    S.integrand z = Real.exp (-β S.D * z^S.D.n) := by
  rw [integrand,h.even_sign hn,mul_neg,β]

theorem integrand_odd (hn : Odd S.D.n) (z : ℝ) :
    S.integrand z = Real.exp (β S.D * z^S.D.n) := by
  rw [integrand,h.odd_sign hn,β]

theorem decaying : IntegrableOn (fun x : ℝ => Real.exp (-β S.D * x^S.D.n)) (Ioi 0) := by
  simpa only [Real.rpow_zero,one_mul,Real.rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0) h.n_cast h.β_pos

theorem partial_integrable (z : ℝ) : IntegrableOn S.integrand (Iic z) := by
  have hz : IntegrableOn S.integrand (Iic 0) := by
    have ht : IntegrableOn (fun x : ℝ => S.integrand (-x)) (Ici (-(0:ℝ))) := by
      simp_rw [h.integrand_left,neg_zero]
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h.decaying
    simpa only [neg_neg] using ht.comp_neg_Iic
  exact (hz.union (S.integrand_cont.integrableOn_Icc (a := 0) (b := z))).mono_set
    (fun x hx => (le_total x 0).imp_right fun h₀ => ⟨h₀,hx⟩)

theorem J_sub (a b : ℝ) : S.J b - S.J a = ∫ t in a..b, S.integrand t :=
  intervalIntegral.integral_Iic_sub_Iic (h.partial_integrable a) (h.partial_integrable b)


theorem J_deriv (z : ℝ) : HasDerivAt S.J (S.integrand z) z := by
  have hd := intervalIntegral.integral_hasDerivAt_right (S.integrand_cont.intervalIntegrable 0 z)
    S.integrand_cont.aestronglyMeasurable.stronglyMeasurableAtFilter S.integrand_cont.continuousAt
  apply (hd.const_add (S.J 0)).congr_of_eventuallyEq
  filter_upwards with t
  rw [← h.J_sub,add_sub_cancel]

theorem J_cont : Continuous S.J := continuous_iff_continuousAt.mpr fun x => (h.J_deriv x).continuousAt

theorem J_mono : StrictMono S.J :=
  strictMono_of_deriv_pos fun x => by rw [(h.J_deriv _).deriv]; exact S.integrand_pos _

theorem J_pos (x : ℝ) : 0 < S.J x :=
  lt_of_le_of_lt (integral_nonneg (μ := volume.restrict (Iic (x-1)))
    (fun t => (S.integrand_pos t).le)) (h.J_mono (sub_one_lt x))

theorem even_integral (hn : Even S.D.n) : Integrable S.integrand := by
  have hr : IntegrableOn S.integrand (Ioi 0) := by
    rw [show S.integrand = _ from funext (h.integrand_even hn)]
    exact h.decaying
  simpa using (h.partial_integrable 0).union hr

theorem total (hi : Integrable S.integrand) :
    Tendsto S.J atTop (𝓝 S.Jinf) := by
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id).const_add (S.J 0)
  have he := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi
  rw [compl_Iic] at he
  rw [Jinf,← he]
  exact ht.congr (fun t => by
    change S.J 0 + (∫ x in (0:ℝ)..t, S.integrand x) = S.J t
    rw [← h.J_sub,add_sub_cancel])

theorem J_limit (hn : Even S.D.n) : Tendsto S.J atTop (𝓝 S.Jinf) :=
  h.total (h.even_integral hn)

theorem J_lt (hn : Even S.D.n) (x : ℝ) : S.J x < S.Jinf :=
  (h.J_mono (lt_add_one x)).trans_le (ge_of_tendsto (h.J_limit hn)
    ((eventually_ge_atTop (x+1)).mono fun _ hx => h.J_mono.monotone hx))

theorem Jinf_pos (hn : Even S.D.n) : 0 < S.Jinf := (h.J_pos 0).trans (h.J_lt hn _)

theorem J_odd (hn : Odd S.D.n) : Tendsto S.J atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hh := intervalIntegral.integral_mono_on (μ := volume) hx (intervalIntegrable_const (c := (1:ℝ)))
    (S.integrand_cont.intervalIntegrable 0 x) (fun t ht => by
      rw [h.integrand_odd hn,Real.one_le_exp_iff]
      exact mul_nonneg h.β_pos.le (pow_nonneg ht.1 _))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,← h.J_sub] at hh
  exact hh.trans (sub_le_self _ (h.J_pos _).le)

theorem integrable_iff : Integrable S.integrand ↔ Even S.D.n := by
  refine ⟨fun hi => ?_,h.even_integral⟩
  by_contra hn
  exact not_tendsto_nhds_of_tendsto_atTop (h.J_odd (Nat.not_even_iff_odd.mp hn)) _ (h.total hi)

end Stage
end Shot
end ReturnLaws
