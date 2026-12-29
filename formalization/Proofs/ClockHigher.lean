module

public import Statement
public import Proofs.ClockExhaustion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The higher-degree limit for physical elapsed time -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}
variable {Φ : Surface ℝ}
variable {Ω : Set ℝ} {β₀ : ℕ → ℝ}

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem frozen :
    ∃ K > 0, Small fun e => ∀ t ∈ Icc 0 T,
      |e * P.extra S G e t -
        ∫ x in S.left..S.D.X t, disparity G S (P.observable G) e (S.target e t) x| ≤ K*e := by
  obtain ⟨C,hC,hc⟩ := h.average
  obtain ⟨_,ht⟩ := h.test
  obtain ⟨ρ,hρ,_,hL,hl⟩ := h.setting.amplitude
  obtain ⟨K,hK,hk⟩ := hl.close hL
  refine ⟨C+K*(S.D.X T-S.left),add_pos hC (mul_pos hK (sub_pos.mpr h.channel.total)),?_⟩
  filter_upwards [hc,h.tracked.allShots.shots,h.setting.amplitude.difference h.tracked.allShots,
    ScaleLimit.id_zero.eventually (gt_mem_nhds hρ),
    ScaleLimit.id_zero.eventually (gt_mem_nhds zero_lt_one)] with e hh hs hi hr he t hu
  have hv := hs _ hu
  have ha := hv.span
  have hd := ht.continuous hv
  have hm : |e*P.extra S G e t - e*G.averaged S (P.observable G) e t| ≤ C*e := by
    rw [← mul_sub,abs_mul,abs_of_pos hv.eps]
    exact (mul_le_of_le_one_left (abs_nonneg _) he.le).trans (hh _ hu)
  refine (abs_sub_le _ (e*G.averaged S (P.observable G) e t) _).trans ?_
  rw [add_mul]
  refine add_le_add hm ?_
  rw [averaged,mul_div_cancel₀ _ hv.eps.ne',← intervalIntegral.integral_sub
    ((hi _ hu).intervalIntegrable_of_Icc ha.le) (hd.intervalIntegrable_of_Icc ha.le)]
  have ha' := sub_pos.mpr ha
  have hb := (mul_le_mul_of_nonneg_left (sub_le_sub_right hv.upto.2 S.left)
    (mul_pos hK hv.eps).le)
  refine le_trans ?_ (hb.trans_eq (by ring : K*e*(S.D.X T-S.left) = K*(S.D.X T-S.left)*e))
  rw [← Real.norm_eq_abs,← abs_of_pos ha']
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le ha.le]
  intro x hx
  rw [integrandDiff,disparity,sub_sub_sub_cancel_right]
  have hx' := Ioc_subset_Icc_self hx
  exact hk _ ⟨hv.eps.le,hr.le⟩ he.le _ (h.full (hv.within hx')) _ (member (hv.bounded _ hx'))

theorem normalized :
    ∃ K > 0, Small fun e => ∀ t ∈ Icc 0 T,
      |e / S.w e ^ (1+S.power) * P.extra S G e t - Timer.full G S (P.observable G) e t| ≤
        K * (e / S.w e ^ (1+S.power)) := by
  obtain ⟨K,hK,hk⟩ := h.frozen
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,ScaleLimit.pos] with e hh he t ht
  have hp := Real.rpow_pos_of_pos (S.w_pos he) (1+S.power)
  rw [Timer.full,segment,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hh _ ht) hp.le

end Delay

theorem Rescaled.physical (h : P.Rescaled S G r R Q T H ε₀ τ₀ J) (c : Cuts S J Ω β₀) :
    P.IntegralLimit S
      (fun i => ε₀ i / S.w (ε₀ i) ^ (1+S.power) * P.extra S G (ε₀ i) (τ₀ i)) J Ω := by
  obtain ⟨K,_,hk⟩ := h.delay.normalized
  obtain ⟨_,ht⟩ := h.delay.test
  refine ⟨c.before,h.integrable c,?_⟩
  have hn := ((h.stage.higher_null h.order).comp h.eps).const_mul K
  rw [mul_zero] at hn
  have hh : Tendsto (fun i => ε₀ i / S.w (ε₀ i) ^ (1+S.power) * P.extra S G (ε₀ i) (τ₀ i) -
      full G S (P.observable G) (ε₀ i) (τ₀ i)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hn
    filter_upwards [h.eps.eventually hk,h.range] with i hi hx
    exact hi _ hx
  simpa only [sub_add_cancel,zero_add] using! hh.add (h.test_limit c ht)

theorem Delay.higher (h : P.Delay S G r R Q T H) (hp : 1 < S.D.p) : P.Higher S G T := by
  intro ε τ he hi σ z
  constructor
  · intro a _ ha
    have hh : P.Rescaled S G r R Q T H ε τ (S.J a) :=
      ⟨h,hp,he,hi,(h.stage.J_cont.tendsto a).comp ha⟩
    obtain ⟨_,hc⟩ := finite_cuts h.stage h.feed a
    exact hh.physical hc
  intro ha
  have hh : P.Rescaled S G r R Q T H ε τ S.Jinf :=
    ⟨h,hp,he,hi,(h.stage.J_limit h.even).comp ha⟩
  obtain ⟨_,hc⟩ := hh.infinite_cuts
  exact hh.physical hc


theorem Setting.law (h : P.Setting S G r R Q) : S.Inner fun T =>
    (∀ ω₀, Allowance ω₀ → S.MassLaw T ω₀) ∧ P.Law S G r T := by
  have hh : Small fun T => Even S.D.n → ∃ H, P.Delay S G r R Q T H := by
    by_cases hn : Even S.D.n
    · obtain ⟨H,_,ht⟩ := h.delays hn
      exact ht.mono (fun _ hv _ => ⟨H,hv⟩)
    exact Eventually.of_forall fun _ he => (hn he).elim
  filter_upwards [h.layout.mass,h.toZone.exits,
    Graph.levels h.toZone.stage.admissible h.toZone.stage.pos h.layout.level,hh]
    with T hm he hl hv
  refine ⟨hm.1,hm.2,hl,he.2,?_⟩
  intro hn
  obtain ⟨_,hd⟩ := hv hn
  exact ⟨hd.late,hd.equilibrium_cont,hd.quadratic,hd.higher⟩

end Timer
end ReturnLaws
