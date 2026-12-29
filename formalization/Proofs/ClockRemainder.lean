module

public import Statement
public import Proofs.ClockDrop

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform control after a fixed interior cut by the rescaled amplitude there -/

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

def full (G : Graph s) (S : Shot s) (Φ : Surface ℝ) (e t : ℝ) :=
  segment G S Φ e (S.target e t) S.left (S.D.X t)

def toCut (G : Graph s) (S : Shot s) (Φ : Surface ℝ) (e t b : ℝ) :=
  segment G S Φ e (S.target e t) S.left (S.point e b)

def tailCost (S : Shot s) (H T K J b : ℝ) :=
  K / gapRate S H T / (multiplier H S.D.P.b * S.profile J b)^(S.D.p-1)

namespace Test
variable (ht : Test S Φ r T K κ)
include ht

theorem split (hv : G.Traverse S r T H e (S.target e t) t)
    (hb : S.point e b ∈ Icc S.left (S.D.X t)) :
    full G S Φ e t - toCut G S Φ e t b =
      segment G S Φ e (S.target e t) (S.point e b) (S.D.X t) := by
  have hc := ht.continuous hv
  have hi := (hc.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc (μ := volume) hb.1
  have hj := (hc.mono (Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc (μ := volume) hb.2
  rw [full,toCut,segment,segment,segment,← intervalIntegral.integral_add_adjacent_intervals hi hj,
    add_div,add_sub_cancel_left]

theorem tail (hv : G.Traverse S r T H e d t) (hp : 1 < S.D.p)
    (ha : a ∈ Icc S.left (S.D.X t)) :
    |∫ x in a..S.D.X t, disparity G S Φ e d x| ≤
      K / gapRate S H T * (e / lifted H (S.m e d) a^(S.D.p-1)) := by
  have hi : Icc a (S.D.X t) ⊆ Icc S.left (S.D.X t) := Icc_subset_Icc_left ha.1
  have hh : ContinuousOn (fun x => K*(S.m e d x-G.branch S x)) (Icc a (S.D.X t)) :=
    continuousOn_const.mul (((linear_test S r T).continuous hv).mono hi)
  have hz := hv.channel.gap_pos
  refine (intervalIntegral.abs_integral_le_integral_abs ha.2).trans ?_
  refine (intervalIntegral.integral_mono_on ha.2
    (((ht.continuous hv).mono hi).intervalIntegrable_of_Icc ha.2).abs
    (hh.intervalIntegrable_of_Icc ha.2) (fun x hx => ht.bound hv (hi hx))).trans ?_
  rw [intervalIntegral.integral_const_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hz).mpr (hv.gap_integral hp ha)) ht.pos.le

theorem remainder (hv : G.Traverse S r T H e (S.target e t) t) (hp : 1 < S.D.p)
    (hb : S.point e b ∈ Icc S.left (S.D.X t)) :
    |full G S Φ e t - toCut G S Φ e t b| ≤ K / gapRate S H T /
      (multiplier H (S.point e b) * S.innerAmplitude e (S.target e t) b)^(S.D.p-1) := by
  have he := hv.eps
  have hw := Real.rpow_pos_of_pos (S.w_pos he) (1+S.power)
  rw [ht.split hv hb,segment,abs_div,abs_of_pos hw]
  refine (div_le_div_of_nonneg_right (ht.tail hv hp hb) hw.le).trans_eq ?_
  rw [mul_div_assoc,div_right_comm e,hv.channel.stage.normalize he,lifted,innerAmplitude,
    ← mul_div_assoc (multiplier H _),div_pow,div_div_eq_mul_div,mul_div_assoc]

end Test


namespace Rescaled
variable (h : P.Rescaled S G r R Q T H ε₀ τ₀ J)
include h

theorem partial_limit (ht : Test S Φ r T K κ) (hb : S.J b < J) :
    Tendsto (fun i => toCut G S Φ (ε₀ i) (τ₀ i) b)
      atTop (𝓝 (κ * ∫ u in Iic b, difference S J u)) :=
  h.initial_integral ht hb

theorem tail_small (ht : Test S Φ r T K κ) (hb : S.J b < J) (hl : tailCost S H T K J b < L) :
    ∀ᶠ i in atTop, |full G S Φ (ε₀ i) (τ₀ i) - toCut G S Φ (ε₀ i) (τ₀ i) b| < L := by
  have hc := ((mult_cont H).continuousAt.tendsto.comp ((h.stage.point_limit b).comp h.eps))
  have hm := (hc.mul (h.amplitude hb)).pow (S.D.p-1)
  have hp := pow_pos (mul_pos (mult_pos H S.D.P.b) (profile_pos h.stage h.feed hb)) (S.D.p-1)
  have hv := (tendsto_const_nhds (x := K/gapRate S H T)).div hm hp.ne'
  filter_upwards [h.traverse,h.before hb,hv.eventually (gt_mem_nhds hl)] with i he hi hh
  exact (ht.remainder he h.order (h.stage.point_in (h.delay.strip.time he.time) hi)).trans_lt hh

theorem bounded_integrals : ∃ M, ∀ b, S.J b < J →
    (∫ u in Iic b, ‖difference S J u‖) ≤ M := by
  have ht := linear_test S r T
  have hx := (h.stage.J_mono (show (-1:ℝ) < 0 by norm_num)).trans_le h.lower
  have hi := h.tail_small ht hx (lt_add_one _)
  have ha := (h.partial_limit ht hx).abs
  let c := |(1:ℝ) * ∫ u in Iic (-1:ℝ), difference S J u| + 1
  refine ⟨c+(tailCost S H T 1 J (-1)+1),?_⟩
  intro b hb
  have hv := h.partial_limit ht hb
  rw [one_mul] at hv
  have he : (∫ u in Iic b, ‖difference S J u‖) = ∫ u in Iic b, difference S J u :=
    setIntegral_congr_fun measurableSet_Iic (fun _ hu => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg
        (lt_of_le_of_lt (h.stage.J_mono.monotone hu) hb))])
  rw [he]
  apply le_of_tendsto hv
  filter_upwards [hi,ha.eventually (gt_mem_nhds (lt_add_one _)),h.before hb,h.traverse]
    with i hs hi' hu hy
  have hx' := h.stage.point_in (h.delay.strip.time hy.time) hu
  have hz : 0 ≤ segment G S linear (ε₀ i) (AtHit S ε₀ τ₀ i) (S.point (ε₀ i) b) (S.D.X (τ₀ i)) := by
    apply div_nonneg _ (Real.rpow_pos_of_pos (S.w_pos hy.eps) _).le
    exact intervalIntegral.integral_nonneg hx'.2 (fun x hy' =>
      sub_nonneg.mpr (hy.barrier (Icc_subset_Icc_left hx'.1 hy')).le)
  rw [AtHit,← ht.split hy hx'] at hz
  change |toCut G S linear (ε₀ i) (τ₀ i) (-1)| < c at hi'
  linarith only [hz,(abs_lt.mp hs).2,(abs_lt.mp hi').2]

end Rescaled
end Timer
end ReturnLaws
