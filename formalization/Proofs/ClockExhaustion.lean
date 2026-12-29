module

public import Statement
public import Proofs.ClockRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exhaustions approaching a finite hit or the infinite scaled endpoint -/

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

structure Cuts (S : Shot s) (J : ℝ) (Ω : Set ℝ) (β : ℕ → ℝ) : Prop where
  meas : MeasurableSet Ω
  before : ∀ u ∈ Ω, S.J u < J
  subset : ∀ i, Iic (β i) ⊆ Ω
  covers : ∀ u ∈ Ω, ∀ᶠ i in atTop, u ≤ β i
  grows : Tendsto (fun i => S.profile J (β i)) atTop atTop

theorem finite_cuts (hs : S.Stage) (hc : 0 < S.D.c) (a : ℝ) :
    ∃ β, Cuts S (S.J a) (Iio a) β := by
  obtain ⟨β,_,hb,ht⟩ := exists_seq_strictMono_tendsto a
  refine ⟨β,measurableSet_Iio,fun _ hu => hs.J_mono hu,
    fun i _ hu => lt_of_le_of_lt hu (hb i),fun u hu =>
      (ht.eventually (lt_mem_nhds hu)).mono (fun _ hi => hi.le),?_⟩
  have hl := ((tendsto_const_nhds (x := S.J a)).sub
    ((hs.J_cont.tendsto a).comp ht)).const_mul ((S.D.p:ℝ)*S.D.c)
  rw [sub_self,mul_zero] at hl
  have hp := one_div_pos.mpr hs.p_cast
  have hd := hl.rpow_const (p := 1/(S.D.p:ℝ)) (.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hd
  have hv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hd,Eventually.of_forall fun i =>
      Real.rpow_pos_of_pos (mul_pos (mul_pos hs.p_cast hc)
        (sub_pos.mpr (hs.J_mono (hb i)))) _⟩)
  have he : Continuous S.innerExp := by unfold Shot.innerExp; fun_prop
  have hn : 0 < S.innerExp a := Real.exp_pos _
  simpa only [Function.comp_apply,Shot.profile,div_eq_mul_inv] using!
    ((he.tendsto a).comp ht).pos_mul_atTop hn hv

theorem Rescaled.infinite_cuts (h : P.Rescaled S G r R Q T H ε₀ τ₀ S.Jinf) :
    ∃ β, Cuts S S.Jinf univ β := by
  obtain ⟨β,hb⟩ := exists_seq_tendsto (atTop : Filter ℝ)
  refine ⟨β,MeasurableSet.univ,fun u _ => h.stage.J_lt h.delay.even u,
    fun _ => subset_univ _,fun u _ => hb.eventually (eventually_ge_atTop u),?_⟩
  apply tendsto_atTop_mono (fun i => h.ordered (h.stage.J_lt h.delay.even (β i)))
  have ha := div_pos (mul_pos h.stage.n_cast (abs_pos.mpr h.stage.α_ne)) h.feed
  have hh : Tendsto (fun i => max (β i) 0) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) hb
  exact ((tendsto_rpow_atTop h.stage.power_pos).comp hh).const_mul_atTop
    (Real.rpow_pos_of_pos ha _)

namespace Cuts
variable (c : Cuts S J Ω β₀)
include c

theorem member (i : ℕ) : S.J (β₀ i) < J := c.before _ (c.subset i le_rfl)

theorem cover : AECover (volume.restrict Ω) atTop (fun i => Iic (β₀ i)) :=
  ⟨(ae_restrict_mem c.meas).mono fun _ hu => c.covers _ hu,fun _ => measurableSet_Iic⟩

theorem restrict (i : ℕ) :
    (volume.restrict Ω).restrict (Iic (β₀ i)) = volume.restrict (Iic (β₀ i)) := by
  rw [Measure.restrict_restrict measurableSet_Iic,inter_eq_left.mpr (c.subset i)]

theorem tail_zero (hp : 1 < S.D.p) (H T K : ℝ) :
    Tendsto (fun i => tailCost S H T K J (β₀ i)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : S.D.p-1 ≠ 0)).comp
    (c.grows.const_mul_atTop (mult_pos H S.D.P.b)))

end Cuts


namespace Rescaled
variable (h : P.Rescaled S G r R Q T H ε₀ τ₀ J) (c : Cuts S J Ω β₀)
include h c

theorem integrable : IntegrableOn (difference S J) Ω := by
  obtain ⟨M,hh⟩ := h.bounded_integrals
  apply c.cover.integrable_of_integral_norm_bounded M
  · intro i
    rw [IntegrableOn,c.restrict]
    exact h.truncated (c.member i)
  filter_upwards with i
  rw [c.restrict]
  exact hh _ (c.member i)

theorem cut_limit : Tendsto (fun j => ∫ u in Iic (β₀ j), difference S J u) atTop
    (𝓝 (∫ u in Ω, difference S J u)) := by
  have hh := c.cover.integral_tendsto_of_countably_generated (h.integrable c)
  simpa only [c.restrict] using hh

theorem test_limit (ht : Test S Φ r T K κ) :
    Tendsto (fun i => full G S Φ (ε₀ i) (τ₀ i)) atTop
      (𝓝 (κ * ∫ u in Ω, difference S J u)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hp : 0 < η/3 := by positivity
  have hh := Metric.tendsto_nhds.mp ((h.cut_limit c).const_mul κ) _ hp
  obtain ⟨j,hj,hq⟩ := (hh.and ((c.tail_zero h.order H T K).eventually (gt_mem_nhds hp))).exists
  filter_upwards [h.tail_small ht (c.member j) hq,
    Metric.tendsto_nhds.mp (h.partial_limit ht (c.member j)) _ hp] with i hi hk
  rw [Real.dist_eq] at hj hk ⊢
  linarith only [hi,hk,hj,abs_sub_le (full G S Φ (ε₀ i) (τ₀ i))
    (toCut G S Φ (ε₀ i) (τ₀ i) (β₀ j)) (κ * ∫ u in Ω, difference S J u),
    abs_sub_le (toCut G S Φ (ε₀ i) (τ₀ i) (β₀ j))
      (κ * ∫ u in Iic (β₀ j), difference S J u) (κ * ∫ u in Ω, difference S J u)]

end Rescaled
end Timer
end ReturnLaws
