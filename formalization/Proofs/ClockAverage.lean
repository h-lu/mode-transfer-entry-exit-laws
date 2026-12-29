module

public import Statement
public import Proofs.ClockPhysical

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Removing the physical orbit from the clock integral -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

def stationary (G : Graph s) (S : Shot s) (V : Surface ℝ) (x : ℝ) := V 0 x (G.branch S x)
def moving (S : Shot s) (V : Surface ℝ) (e d x : ℝ) := V e x (S.m e d x)

theorem Expands.cont (h : Expands F₀ S.left S.right r) (hc : G.Channel S r T H) :
    ContinuousOn (stationary G S F₀) (Icc S.left (S.D.X T)) := by
  obtain ⟨_,hρ,_,_,hv⟩ := h
  intro x hx
  have hh := hc.column hx
  have hy := hv.slice_at (left_mem_Icc.mpr hρ.le) (Icc_subset_Icc_right hc.upper hx)
    (Icc_subset_Icc_left (neg_nonpos.mpr hh.radius.le) hh.mem)
  exact (show ContinuousAt (stationary G S F₀) x from hy.continuousAt.tendsto.comp
    ((continuousAt_id (x := x)).prodMk (hc.continuous x hx))).continuousWithinAt

theorem Expands.paths (h : Expands F₀ S.left S.right r) (hc : G.AllShots S r T H) :
    Small fun e => ∀ t ∈ Icc 0 T, ContinuousOn (moving S F₀ e (S.target e t))
      (Icc S.left (S.D.X t)) := by
  obtain ⟨_,hρ,_,_,hv⟩ := h
  filter_upwards [hc.shots,ScaleLimit.id_zero.eventually (gt_mem_nhds hρ)] with e he hr t ht x hx
  have hh := he t ht
  have hv' := hv.slice_at ⟨hh.eps.le,hr.le⟩
    (Icc_subset_Icc_right hc.channel.upper (hh.within hx)) (member (hh.bounded _ hx))
  exact (show ContinuousAt (moving S F₀ e (S.target e t)) x from
    hv'.continuousAt.tendsto.comp
      ((continuousAt_id (x := x)).prodMk (hh.regular _ hx).continuousAt)).continuousWithinAt

theorem Expands.difference (h : Expands F₀ S.left S.right r) (hc : G.AllShots S r T H) :
    Small fun e => ∀ t ∈ Icc 0 T,
      ContinuousOn (G.integrandDiff S F₀ e (S.target e t)) (Icc S.left (S.D.X t)) := by
  filter_upwards [h.paths hc] with e he t ht
  exact (he _ ht).sub ((h.cont hc.channel).mono (Icc_subset_Icc_right (hc.channel.coord ht).2))

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem equilibrium_cont :
    ContinuousOn (fun x => P.k x (G.equilibrium S x) 0 - P.k x 0 0) (Icc S.D.P.b (S.D.X T)) :=
  (h.setting.amplitude.cont h.channel).mono (Icc_subset_Icc_left h.channel.left.le)

theorem stationary_zero (hx : x ∈ Icc S.left S.D.P.b) :
    stationary G S (P.observable G) x = 0 := by
  obtain ⟨ρ,hρ,_,_,hv⟩ := h.tracked.localGraph.2.1
  have hs := Icc_subset_Icc_right (h.channel.right.le.trans h.upper) hx
  have hh := (hv.2.2.2.2.2 _ hs _ ⟨neg_nonpos.mpr h.radius.le,h.radius.le⟩).2 0
    (left_mem_Icc.mpr hρ.le)
  rw [stationary,branch_zero G S hx.2,observable,hh.1,sub_self]

theorem stationary_integral (ht : t ∈ Icc 0 T) :
    (∫ x in S.left..S.D.X t, stationary G S (P.observable G) x) =
      ∫ x in S.D.P.b..S.D.X t, (P.k x (G.equilibrium S x) 0 - P.k x 0 0) := by
  have hc := h.setting.amplitude.cont h.channel
  have hx := h.channel.coord ht
  have hi := (hc.mono (Icc_subset_Icc_right h.channel.right.le)).intervalIntegrable_of_Icc
    (μ := volume) h.channel.left.le
  have hj := (hc.mono (Icc_subset_Icc h.channel.left.le hx.2)).intervalIntegrable_of_Icc
    (μ := volume) hx.1
  have he : EqOn (stationary G S (P.observable G)) (fun _ => 0) (uIcc S.left S.D.P.b) := by
    rw [uIcc_of_le h.channel.left.le]
    exact fun _ hy => h.stationary_zero hy
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,intervalIntegral.integral_congr he,
    intervalIntegral.integral_zero,zero_add]
  rfl


theorem rewrite_extra (he : 0 < e) (ht : t ∈ Icc 0 T)
    (hr : P.Reading S R Q e (S.target e t) t)
    (hc : ContinuousOn (moving S (P.observable G) e (S.target e t)) (Icc S.left (S.D.X t))) :
    e*(P.extra S G e t - G.averaged S (P.observable G) e t) =
      (∫ x in S.start..S.left, P.excess S e (S.target e t) x) +
      ∫ x in S.left..S.D.X t,
        (P.excess S e (S.target e t) x - moving S (P.observable G) e (S.target e t) x) := by
  have ha := h.channel.span ht
  have hi := hr.excess_cont
  have hb := ((h.setting.amplitude.cont h.channel).mono
    (Icc_subset_Icc_right (h.channel.coord ht).2)).intervalIntegrable_of_Icc (μ := volume) ha.le
  have hl := (hi.mono (Icc_subset_Icc_right ha.le)).intervalIntegrable_of_Icc
    (μ := volume) h.stage.ordered
  have hu := (hi.mono (Icc_subset_Icc_left h.stage.ordered)).intervalIntegrable_of_Icc
    (μ := volume) ha.le
  have hm := hc.intervalIntegrable_of_Icc (μ := volume) ha.le
  rw [extra,reference,averaged,mul_sub,mul_div_cancel₀ _ he.ne',mul_sub,mul_add,
    mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne',← sub_sub,hr.identity,
    ← h.stationary_integral ht,← intervalIntegral.integral_add_adjacent_intervals hl hu,
    intervalIntegral.integral_sub hu hm]
  change _ - (∫ x in S.left..S.D.X t,
    (moving S (P.observable G) e (S.target e t) x - stationary G S (P.observable G) x)) = _
  rw [intervalIntegral.integral_sub hm hb]
  ring


theorem average :
    ∃ C > 0, Small fun e => ∀ t ∈ Icc 0 T,
      |P.extra S G e t - G.averaged S (P.observable G) e t| ≤ C*e := by
  obtain ⟨M,hM,hh⟩ := h.deviation
  have hi := sub_nonneg.mpr h.stage.ordered
  have hl := sub_pos.mpr h.channel.total
  refine ⟨Q*(S.left-S.start) + M*(S.D.X T-S.left),
    add_pos_of_nonneg_of_pos (mul_nonneg h.size.le hi) (mul_pos hM hl),?_⟩
  filter_upwards [h.incoming,hh,h.readings,h.setting.amplitude.paths h.tracked.allShots]
    with e hr he ht hc t hs
  have hp := (ht _ hs).eps.1
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul] -- combine the signed error before estimating the integrals
  rw [abs_of_pos hp,h.rewrite_extra hp hs (ht _ hs) (hc _ hs)]
  apply (abs_add_le _ _).trans
  have ha := h.channel.span hs
  have hb : |∫ x in S.start..S.left, P.excess S e (S.target e t) x| ≤ Q*e^2*(S.left-S.start) := by
    rw [← Real.norm_eq_abs,← abs_of_nonneg hi]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le h.stage.ordered]
    exact fun _ hx => by rw [Real.norm_eq_abs]; exact hr _ hs _ (Ioc_subset_Icc_self hx)
  have hd : |∫ x in S.left..S.D.X t, (P.excess S e (S.target e t) x -
      moving S (P.observable G) e (S.target e t) x)| ≤ M*e^2*(S.D.X t-S.left) := by
    rw [← Real.norm_eq_abs,← abs_of_pos (sub_pos.mpr ha)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ha.le]
    exact fun _ hx => by rw [Real.norm_eq_abs]; exact he _ hs _ (Ioc_subset_Icc_self hx)
  exact (add_le_add hb (hd.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (h.channel.coord hs).2 _) (by positivity)))).trans_eq (by ring)

end Delay
end Timer
end ReturnLaws
