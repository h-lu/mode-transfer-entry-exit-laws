module

public import Statement
public import Proofs.ContactSmall

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Comparison with the limiting maximum and exact exclusion below threshold -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

theorem Regular.threshold_law (h : P.Regular n) (hc : P.Controlled)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) (hn : Even n) :
    ∃ C > 0, Small fun e => P.ThresholdLaw n T e C := by
  obtain ⟨M,hM,hg⟩ := h.log_data hc hT ht
  obtain ⟨z,hz,hm⟩ := h.crit_max hn
  let L := max (P.layer n M) (P.layer n |P.transport P.b|)
  have hl : P.layer n M ≤ L := le_max_left _ _
  have hr : P.layer n |P.transport P.b| ≤ L := le_max_right _ _
  have hL := (P.layer_pos n M).trans_le hl
  have hm' := zero_lt_one.trans_le hM
  have hz' : z ∈ Icc (-L) L := Icc_subset_Icc (neg_le_neg hr) hr hz
  refine ⟨M*L^2 + M*L,by positivity,?_⟩
  filter_upwards [hg,zeta_control h.order hT L] with e he hw
  obtain ⟨y,hy,hy'⟩ := h.scaled_min hn he
  have h₀ := zeta_pos n he.small
  have h₁ := he.critical_error hw.1 hw.2 hz'
  have h₂ := he.critical_error hw.1 hw.2 (Icc_subset_Icc (neg_le_neg hl) hl hy)
  rw [hy',neg_div] at h₂
  rw [neg_div] at h₁
  obtain ⟨_,_,_,_,hmin⟩ := he.min_level
  have hmax : P.critical n y ≤ P.critical n z := hm.2 (mem_range_self _)
  have ht' := div_le_div_of_nonneg_right (hmin _ (scaled_mem h₀ hw.2 hz')) h₀.le
  exact ⟨z,hm,abs_le.mpr ⟨by linarith only [(abs_le.mp h₂).2,hmax],
    by linarith only [(abs_le.mp h₁).1,ht']⟩⟩

theorem Regular.threshold_lower (h : P.Regular n) (hg : P.LogData n T e M)
    (hn : Even n) :
    -(M*P.layer n M)*zeta n e ≤ P.threshold n T e := by
  obtain ⟨t,ht,ht',h₀,_⟩ := hg.min_level
  have hw := zeta_pos n hg.small
  have hm := zero_lt_one.trans_le hg.large
  let z := t/zeta n e
  have hz : zeta n e*z = t := mul_div_cancel₀ _ hw.ne'
  have hh := hg.level_scale z
  rw [hz,ht',neg_div] at hh
  have hl := hg.log_scale (show zeta n e*z ∈ Icc (-T) T by rw [hz]; exact ht)
  rw [hz] at hl
  have ha := h.even_loc hn (z := z) (x := P.logR n e t/zeta n e)
    (by rw [← hh]; exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg h₀ hw.le)) hl
  have hb := (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left ha hm.le))
  have hp : P.α n*z^n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (h.negative hn).le
    (by rw [← hn.pow_abs]; positivity)
  rw [← le_div_iff₀ hw]
  linarith only [hh,hb,hp]

end Contact
end ReturnLaws

