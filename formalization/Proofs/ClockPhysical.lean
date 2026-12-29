module

public import Statement
public import Proofs.ClockDelay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform physical tracking to the order required by the clock -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem Timing.early_m (h : S.Timing T e d C ξ K L B A)
    (ht : S.Hit e d t) (hx : x ∈ Icc S.left (S.cutPoint e d B)) :
    S.m e d x ≤ (2*S.δ*A)*e^2 := by
  have hi := Icc_subset_Icc_right (h.stage.span h.cut_mem).2 hx
  obtain ⟨u,hu,rfl⟩ := h.stage.cover hi
  have hv : u ∈ Icc (-S.T₁) (-(B*S.length e d)) :=
    ⟨hu.1,(h.stage.mono.le_iff_le hu h.cut_mem).mp hx.2⟩
  have hd := h.sample.density _ (.inl ht) _ (Icc_subset_Icc_right (h.split ht).2 hx)
  have hm := ratio_upper h.stage.p_pos hd.size hd.amplitude.1 (by norm_num : (1:ℝ) ≤ 2)
    (h.early_stock ht hv)
  linarith only [hm,h.early_M hv]

end Shot

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem incoming :
    Small fun e => ∀ t ∈ Icc 0 T, ∀ x ∈ Icc S.start S.left,
      |P.excess S e (S.target e t) x| ≤ Q*e^2 := by
  obtain ⟨_,_,_,_,_,_,ht⟩ := h.cases
  filter_upwards [ht,h.readings] with e he hr t hh x hx
  have hl := h.channel.span hh
  exact ((hr _ hh).diff_le (Icc_subset_Icc_right hl.le hx)).trans
    (mul_le_mul_of_nonneg_left ((he _ hh).incoming _ hx) h.size.le)

theorem physical :
    ∃ M > 0, Small fun e => ∀ t ∈ Icc 0 T, ∀ x ∈ Icc S.left (S.D.X t),
      ‖S.y e (S.target e t) x - G.Y e x (S.m e (S.target e t) x)‖ ≤ M*e^2 := by
  obtain ⟨_,_,_,_,B,A,ht⟩ := h.cases
  obtain ⟨C,hC,ξ,hξ,hh⟩ := h.tracked.traces
  have hp := half_pos (sub_pos.mpr h.channel.left)
  refine ⟨max r (C*(2*S.δ*A)),lt_max_of_lt_left h.radius,?_⟩
  filter_upwards [ht,hh,h.cut_away B,h.tracked.static.shooting,
    square_decay (mul_pos hξ hp) C] with e he hb ha hs hw t hi x hx
  let d := S.target e t
  have hu := (hb _ hi).tracks t (.inl (hs.hit hi)) x hx
  have hm := hu.1
  apply hu.2.2.2.1.trans
  rcases le_total x (S.cutPoint e d B) with hl|hl
  · have hd := (he _ hi).early_m (hs.hit hi) ⟨hx.1,hl⟩
    have hz : Real.exp (-ξ*(x-S.left)/e) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hξ.le)
          (sub_nonneg.mpr hx.1)) hs.pos.le)
    refine (mul_le_of_le_one_right (mul_pos hC hm.1).le hz).trans ?_
    exact (mul_le_mul_of_nonneg_left hd hC.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hz : C*Real.exp (-ξ*(x-S.left)/e) ≤ e^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le) hw
    rw [neg_mul]
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
      ((ha t hi).trans (sub_le_sub_right hl _)) hξ.le)) hs.pos.le
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul (hm.2.le.trans (le_max_left _ _)) hz (by positivity)
    (lt_max_of_lt_left h.radius).le


theorem deviation :
    ∃ M > 0, Small fun e => ∀ t ∈ Icc 0 T, ∀ x ∈ Icc S.left (S.D.X t),
      |P.excess S e (S.target e t) x - P.observable G e x (S.m e (S.target e t) x)| ≤ M*e^2 := by
  obtain ⟨M,hM,hh⟩ := h.physical
  obtain ⟨ρ,C,J,hp⟩ := h.setting.packet
  refine ⟨Q*M,mul_pos h.size hM,?_⟩
  filter_upwards [hh,h.readings,h.tracked.allShots.shots,
    ScaleLimit.id_zero.eventually (gt_mem_nhds hp.width)] with e he hr ht hρ t hi x hx
  have hs := hr t hi
  have ha := ht t hi
  have hm := ha.bounded _ hx
  have hz := Icc_subset_Icc_left h.stage.ordered hx
  have hb := (hp.packet _ (h.full (ha.within hx)) _ (member hm)
    e ⟨hs.eps.1.le,hρ.le⟩).site.bounded.size
  rw [abs_of_pos hm.1] at hb
  have hy := hb.trans ((mul_le_mul_of_nonneg_left hm.2.le two_pos.le).trans h.setting.smallGraph)
  rw [excess,observable,actual,rest,sub_sub_sub_cancel_right,mul_assoc]
  exact (h.setting.tube.vary (hs.within hz) (hs.bound hz) hy
    (Ioc_subset_Icc_self hs.eps)).trans (mul_le_mul_of_nonneg_left (he _ hi _ hx) h.size.le)

end Delay
end Timer
end ReturnLaws
