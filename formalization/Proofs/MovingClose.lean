module

public import Statement
public import Proofs.MovingBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Subexponential entrance data and all-order estimates in the open interval -/

set_option synthInstance.maxHeartbeats 160000
open Asymptotics Lyapunov
namespace Moving
variable {n : ℕ} {a b d e t s x C K M : ℝ}

def Tame (D : ℝ → ℝ) := ∀ c > 0, Small fun e => |D e| ≤ Real.exp (c/e)

namespace Tame
variable {D G : ℝ → ℝ}

theorem const (c : ℝ) : Tame (fun _ => c) := by
  intro r hr
  filter_upwards [ScaleLimit.grows hr |c| 0] with e he
  simpa using he.le

theorem mul (h : Tame D) (g : Tame G) : Tame (fun e => D e * G e) := by
  intro c hc
  filter_upwards [h (c/2) (by positivity),g (c/2) (by positivity)] with e hd hg
  rw [abs_mul]
  apply (mul_le_mul hd hg (abs_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← add_div,add_halves]

theorem mono (h : Tame D) (hg : Small fun e => |G e| ≤ |D e|) : Tame G := by
  intro c hc
  filter_upwards [hg,h c hc] with e h₁ h₂
  exact h₁.trans h₂

theorem log (h : Tendsto (fun e => e*Real.log |D e|) (𝓝[>] 0) (𝓝 0)) : Tame D := by
  intro c hc
  filter_upwards [ScaleLimit.pos,h.eventually (gt_mem_nhds hc)] with e he hh
  by_cases h' : D e = 0
  · simpa [h'] using (Real.exp_pos (c/e)).le
  rw [← Real.log_le_log_iff (abs_pos.mpr h') (Real.exp_pos _),Real.log_exp,le_div_iff₀ he,mul_comm]
  exact hh.le

theorem log_plus (h : Tendsto (fun e => e*max (Real.log |D e|) 0) (𝓝[>] 0) (𝓝 0)) :
    Tame D := by
  intro c hc
  filter_upwards [ScaleLimit.pos,h.eventually (gt_mem_nhds hc)] with e he hh
  by_cases h' : D e = 0
  · simpa [h'] using (Real.exp_pos (c/e)).le
  rw [← Real.log_le_log_iff (abs_pos.mpr h') (Real.exp_pos _),Real.log_exp,le_div_iff₀ he,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) he.le).trans hh.le

theorem absorbed (h : Tame D) (hK : 0 < K) (hs : a < s) :
    Small fun e => ∀ t ≥ s, D e * tail K e a t ≤ e := by
  let c := decay K*(s-a)/2
  have hd := decay_pos hK
  have hc : 0 < c := half_pos (mul_pos hd (sub_pos.mpr hs))
  filter_upwards [ScaleLimit.pos,h c hc,ScaleLimit.linear hc 1] with e he hd' hl
  intro t ht
  apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd') (tail_pos K e a t).le).trans
  apply le_trans _ hl
  rw [tail,← Real.exp_add,← add_div,one_mul]
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ he.le
  unfold c
  linarith only [mul_le_mul_of_nonneg_left ht hd.le]

end Tame


namespace Frame
variable {F : Frame n} {y : ℝ → Vec n} {Y : ℝ → ℝ → Vec n} {D : ℝ → ℝ}

theorem tame_perp (F : Frame n) (h : Tame fun e => ‖Y e a‖) :
    Tame fun e => ‖F.perp (Y e) a‖ := by
  refine ((Tame.const (1+‖F.L a‖*‖F.V a‖)).mul h).mono (Eventually.of_forall ?_)
  intro e
  rw [abs_norm]
  exact (F.perp_bound _ _).trans (le_abs_self _)

theorem near_est (hc : Channel F.B (F.amp y) (F.perp y) a b e K d)
    (he : e ≤ 1) (hl : Lyapunov.cost a b K*e ≤ 1/2) (hb : F.amp y b = 1)
    (hs : Source (F.perp y) a b d M) (ht : t ∈ Icc a b) (hm : M*tail K e a t ≤ e) :
    |F.amp y t - 1| ≤ 8*Lyapunov.cost a b K*e ∧
      ‖F.perp y t‖ ≤ (K + 6*K*gain K)*e := by
  have hk := hc.pos
  have hg := gain_pos hk
  have hx := hc.small
  have h₁ := hc.majorize he hl (by norm_num : (0:ℝ) < 1) (by simp [hb]) hs
  have h₂ := hc.slow_bound he zero_le_one hs (by norm_num : (0:ℝ) ≤ 3) h₁ ht
  have h₃ := hc.fast_bound zero_le_one hs (by norm_num : (0:ℝ) ≤ 3) h₁ ht
  have hw : weight K e a 1 M t ≤ 2 := by unfold weight; linarith
  rw [hb] at h₂
  have hcost := cost_pos hc.span hk
  constructor
  · linarith only [h₂,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ Lyapunov.cost a b K*e by positivity)]
  · linarith only [h₃,mul_le_mul_of_nonneg_left hm hk.le,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ gain K*e*K by positivity)]


theorem Regular.close (h : F.Regular a b d)
    (hy : Small fun e => F.Flow (Y e) a b d e)
    (hb : Small fun e => F.amp (Y e) b = 1)
    (hs : Small fun e => Source (F.perp (Y e)) a b d (D e))
    (ht : Tame D) (hx : x ∈ Ioo a b) (j : ℕ) : JetClose j Y F.V x := by
  obtain ⟨K,hK,hc⟩ := h.channel
  obtain ⟨s,hs₁,hs₂⟩ := exists_between hx.1
  have h₀ : ∀ᶠ z in tube x,
      |F.amp (Y z.1) z.2 - 1| ≤ 8*Lyapunov.cost a b K*z.1 ∧
      ‖F.perp (Y z.1) z.2‖ ≤ (K + 6*K*gain K)*z.1 := by
    filter_upwards [Eventually.prod_inl hy (𝓝 x),Eventually.prod_inl hb (𝓝 x),
      Eventually.prod_inl hs (𝓝 x),Eventually.prod_inl hc (𝓝 x),
      Eventually.prod_inl (ht.absorbed hK.pos hs₁) (𝓝 x),
      (eventually_mem_set.mpr (Ioo_mem_nhds hs₂ hx.2)).prod_inr (𝓝[>] (0:ℝ))]
      with z hy' hb' hs' hc' ht' hz
    exact near_est (hc'.2.2 _ hy') hc'.1 hc'.2.1 hb' hs'
      ⟨(hs₁.trans hz.1).le,hz.2.le⟩ (ht' _ hz.1.le)
  have hp : (fun z => F.amp (Y z.1) z.2 - 1) =O[tube x] (fun z => z.1) := by
    refine IsBigO.of_bound (8*Lyapunov.cost a b K) ?_
    filter_upwards [h₀,tube_pos x] with z hz he
    simpa only [Real.norm_eq_abs,abs_of_pos he] using hz.1
  have hq : (fun z => F.perp (Y z.1) z.2) =O[tube x] (fun z => z.1) := by
    refine IsBigO.of_bound (K + 6*K*gain K) ?_
    filter_upwards [h₀,tube_pos x] with z hz he
    simpa only [Real.norm_eq_abs,abs_of_pos he] using hz.2
  obtain ⟨hp',hq'⟩ := (h.system hy hx).close hK hx h.dir hp hq j
  have hv := JetClose.fixed ((h.v _ (Ioo_subset_Icc_self hx)).of_le (m := j) (by simp))
  refine ((hp'.smul hv).add hq').congr ?_ ?_
  · filter_upwards with z
    simp [perp]
  · filter_upwards with z
    simp

end Frame
end Moving
end ReturnLaws
