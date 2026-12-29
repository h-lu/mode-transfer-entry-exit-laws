module

public import Statement
public import Proofs.ClockRescaled

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Pointwise limits and domination on every interval ending before the scaled hit -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem Stage.point_in (hs : S.Stage) (ht : t ∈ Icc (-S.T₁) S.T₁)
    (hu : S.w e*u ∈ Icc (-S.T₁) t) :
    S.point e u ∈ Icc S.left (S.D.X t) := by
  have hi := Icc_subset_Icc_right ht.2 hu
  exact ⟨(hs.span hi).1,hs.mono.monotoneOn hi ht hu.2⟩

theorem Timing.amplitude_eq (h : S.Timing T e d C ξ K L B A) (ht : S.Hit e d t)
    (hu : S.w e*u ∈ Icc (-S.T₁) t) :
    S.innerAmplitude e d u =
      S.scaledHeight e d / (S.stock e d (S.w e*u))^(1/(S.D.p:ℝ)) *
        S.D.P.R S.D.n e (S.w e*u) * S.innerExp u := by
  have hi := Ioc_subset_Icc_self ht.1
  have hm := h.sample.density _ (.inl ht) _ (h.stage.point_in hi hu)
  have hp := div_pos hm.size hm.amplitude.1
  have ha := h.sample.ray.inner_size h.stage h.eps h.height (Icc_subset_Icc_right hi.2 hu)
  unfold point at hp
  rw [stock,W,one_div,Real.pow_rpow_inv_natCast hp.le h.stage.p_pos.ne']
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← ha]
  unfold innerAmplitude point
  have hv := hm.size
  unfold point at hv
  have hw := hm.amplitude.1
  unfold point at hw
  field_simp

theorem Timing.amplitude_bound (h : S.Timing T e d C ξ K L B A) (ht : S.Hit e d t)
    (hb : S.w e*b ∈ Icc (-S.T₁) t) (hu : S.w e*u ∈ Icc (-S.T₁) (S.w e*b)) :
    S.innerAmplitude e d u ≤
      S.scaledHeight e d / (S.stock e d (S.w e*b))^(1/(S.D.p:ℝ)) * A * S.innerExp u := by
  have hi := Icc_subset_Icc_right hb.2 hu
  have hw := h.toBand.stock_anti (.inl ht) hi hb hu.2
  have hs := (h.toBand.stock_range (.inl ht) hb).1
  have ha := h.stage.scaled_pos h.eps h.height
  have hd := h.modulation _ (Icc_subset_Icc_right ht.1.2 hi)
  rw [h.amplitude_eq ht hi]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos hs _)
      (Real.rpow_le_rpow hs.le hw (by positivity))) hd.2.1 hd.1.le (by positivity))
    (Real.exp_pos _).le

theorem profile_pos (hs : S.Stage) (hc : 0 < S.D.c) (hu : S.J u < J) :
    0 < S.profile J u :=
  div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
    (mul_pos (mul_pos hs.p_cast hc) (sub_pos.mpr hu)) _)

end Shot

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}

namespace Rescaled
variable (h : P.Rescaled S G r R Q T H ε₀ τ₀ J)
include h

theorem fraction (hu : S.J u < J) :
    Tendsto (fun i => S.scaledHeight (ε₀ i) (AtHit S ε₀ τ₀ i) /
      (S.stock (ε₀ i) (AtHit S ε₀ τ₀ i) (S.w (ε₀ i)*u))^(1/(S.D.p:ℝ))) atTop
        (𝓝 (1/((S.D.p:ℝ)*S.D.c*(J-S.J u))^(1/(S.D.p:ℝ)))) := by
  have hp := sub_pos.mpr ((div_lt_one h.pos).mpr hu)
  have hc := mul_pos h.stage.p_cast h.feed
  have hj := h.pos
  have hh := h.height.div ((h.stock hu).rpow_const (.inl hp.ne') (p := 1/(S.D.p:ℝ)))
    (Real.rpow_pos_of_pos hp _).ne'
  rw [Real.div_rpow one_pos.le (mul_pos hc hj).le,Real.one_rpow,div_div,
    ← Real.mul_rpow (mul_pos hc hj).le hp.le,show (S.D.p:ℝ)*S.D.c*J*(1-S.J u/J) =
      (S.D.p:ℝ)*S.D.c*(J-S.J u) by field_simp] at hh
  exact hh

theorem amplitude (hu : S.J u < J) :
    Tendsto (fun i => S.innerAmplitude (ε₀ i) (AtHit S ε₀ τ₀ i) u) atTop
      (𝓝 (S.profile J u)) := by
  obtain ⟨_,_,_,_,_,_,ht⟩ := h.timing
  have hh := ((h.fraction hu).mul (h.stage.R_inner h.eps u)).mul_const (S.innerExp u)
  rw [mul_one,div_mul_eq_mul_div,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [ht,h.hit,h.before hu] with i hi hs he
  exact (hi.amplitude_eq hs he).symm


theorem amplitude_null (hu : S.J u < J) :
    Tendsto (fun i => S.m (ε₀ i) (AtHit S ε₀ τ₀ i) (S.point (ε₀ i) u)) atTop (𝓝 0) := by
  have hh := (h.amplitude hu).mul (h.stage.height_null.comp h.eps)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.positive] with i hi
  rw [innerAmplitude,Function.comp_apply,div_mul_cancel₀ _ (S.height_pos hi).ne']

theorem bound (hb : S.J b < J) :
    ∃ N > 0, ∀ᶠ i in atTop, ∀ u, S.w (ε₀ i)*u ∈ Icc (-S.T₁) (S.w (ε₀ i)*b) →
      S.innerAmplitude (ε₀ i) (AtHit S ε₀ τ₀ i) u ≤ N * S.innerExp u := by
  obtain ⟨_,_,_,_,_,A,ht⟩ := h.timing
  have hh := (h.fraction hb).mul_const A
  obtain ⟨N,hn,hh'⟩ := exists_gt (max 0 (1/((S.D.p:ℝ)*S.D.c*(J-S.J b))^(1/(S.D.p:ℝ))*A))
    |>.imp (fun _ ha => max_lt_iff.mp ha)
  refine ⟨N,hn,?_⟩
  filter_upwards [ht,h.hit,h.before hb,hh.eventually (gt_mem_nhds hh')] with i hi hs he hu u hv
  exact (hi.amplitude_bound hs he hv).trans (mul_le_mul_of_nonneg_right hu.le (Real.exp_pos _).le)

theorem ordered (hu : S.J u < J) : S.branchModel u ≤ S.profile J u := by
  apply le_of_tendsto_of_tendsto ((h.delay.branch_limit u).comp h.eps) (h.amplitude hu)
  filter_upwards [h.positive,h.before hu,h.traverse] with i he hi ht
  have hx := h.stage.point_in (h.delay.strip.time ht.time) hi
  exact div_le_div_of_nonneg_right (ht.barrier hx).le (S.height_pos he).le

theorem nonneg (hu : S.J u < J) : 0 ≤ difference S J u := sub_nonneg.mpr (h.ordered hu)

theorem truncated (hb : S.J b < J) : IntegrableOn (difference S J) (Iic b) := by
  have hp := h.stage.p_cast
  have hc := h.feed
  have hh := sub_pos.mpr hb
  let M := ((S.D.p:ℝ)*S.D.c*(J-S.J b))^(1/(S.D.p:ℝ))
  have hM : 0 < M := by unfold M; positivity
  have hm : ∀ u ∈ Iic b, S.J u < J :=
    fun _ hu => lt_of_le_of_lt (h.stage.J_mono.monotone hu) hb
  have hi : ContinuousOn (difference S J) (Iic b) := by
    have hd : ContinuousOn (fun u => ((S.D.p:ℝ)*S.D.c*(J-S.J u))^(1/(S.D.p:ℝ))) (Iic b) :=
      (continuousOn_const.mul (continuousOn_const.sub h.stage.J_cont.continuousOn)).rpow_const
        (fun _ _ => Or.inr (by positivity))
    have hn (u) (hu : u ∈ Iic b) :
        ((S.D.p:ℝ)*S.D.c*(J-S.J u))^(1/(S.D.p:ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (mul_pos hp hc) (sub_pos.mpr (hm _ hu))) _).ne'
    have ha : Continuous S.innerExp := by unfold innerExp; fun_prop
    exact (ha.continuousOn.div hd hn).sub (continuousOn_const.mul
      (((continuous_id.max continuous_const).continuousOn).rpow_const (fun _ _ => Or.inr h.stage.power_pos.le)))
  apply ((h.stage.inner_partial b).div_const M).mono' (hi.aestronglyMeasurable measurableSet_Iic)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg (hm _ hu))]
  refine (sub_le_self (S.profile J u) (show 0 ≤ S.branchModel u from by
    unfold branchModel; positivity)).trans ?_
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hM (Real.rpow_le_rpow
    (mul_pos (mul_pos hp hc) hh).le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (h.stage.J_mono.monotone hu) _) (mul_pos hp hc).le) (by positivity))

end Rescaled
end Timer
end ReturnLaws
