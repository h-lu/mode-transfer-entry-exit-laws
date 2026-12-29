module

public import Statement
public import Proofs.ContactObservation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Attainment of the exact threshold and stationary physical equality -/

open Moving
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

namespace LogData
variable (h : P.LogData n T e M)
include h

theorem endpoints : -T ≤ T := (neg_lt_self h.pos).le

theorem level_zero : P.level n e 0 = 0 := by
  have hn : n ≠ 0 := by have := h.order; omega
  simp [level,h.zero,zero_pow hn]

theorem min_level :
    ∃ t ∈ Icc (-T) T, P.level n e t = P.threshold n T e ∧
      P.threshold n T e ≤ 0 ∧ ∀ s ∈ Icc (-T) T, P.threshold n T e ≤ P.level n e s := by
  have hc : ContinuousOn (P.level n e) (Icc (-T) T) := by
    intro t ht
    exact (continuousAt_const.mul (continuousAt_id.pow n) |>.div_const e |>.sub
      (h.smooth _ ht).continuousAt).continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,h.center⟩ hc
  have hl : IsLeast (P.level n e '' Icc (-T) T) (P.level n e t) :=
    ⟨⟨t,ht,rfl⟩,by rintro _ ⟨s,hs,rfl⟩; exact hm hs⟩
  unfold threshold
  rw [hl.csInf_eq]
  exact ⟨t,ht,rfl,(hm h.center).trans_eq h.level_zero,fun _ hs => hm hs⟩

end LogData
namespace Observed
variable (h : P.Observed n δ T e M)
include h

theorem stationary (ht : t ∈ Ioo (-T) T)
    (hm : ∀ s ∈ Icc (-T) T, P.level n e t ≤ P.level n e s) :
    deriv (P.f n δ e) t = 0 := by
  have hM : IsMaxOn (P.f n δ e) (Icc (-T) T) t := by
    intro z hz
    change P.f n δ e z ≤ P.f n δ e t
    rw [P.f_level n δ h.logs.small,P.f_level n δ h.logs.small]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm z hz) _) h.logs.small.le
  exact (hM.isLocalMax (Icc_mem_nhds ht.1 ht.2)).deriv_eq_zero

theorem physical_peak (ht : t ∈ Ioo (-T) T) (hz : P.f n δ e t = 0)
    (hm : ∀ s ∈ Icc (-T) T, P.f n δ e s ≤ 0) :
    deriv (fun x => ‖P.Y e x‖) (P.X n t) = 0 := by
  have hl := left_mem_Icc.mpr h.logs.endpoints
  have hr := right_mem_Icc.mpr h.logs.endpoints
  have hi := Ioo_subset_Icc_self ht
  have hM : IsMaxOn (fun x => ‖P.Y e x‖) (Icc (P.X n (-T)) (P.X n T)) (P.X n t) := by
    intro x hx
    obtain ⟨z,hz',rfl⟩ := h.coord.cover hl hr h.logs.endpoints hx
    exact ((h.le hz').mp (hm z hz')).trans_eq ((h.eq hi).mp hz).symm
  exact (hM.isLocalMax (Icc_mem_nhds (h.coord.2.2.2.1 hl hi ht.1)
    (h.coord.2.2.2.1 hi hr ht.2))).deriv_eq_zero


theorem even_test (hl : 0 < P.level n e (-T)) (hr : 0 < P.level n e T) :
    P.EvenTest n δ T e := by
  obtain ⟨s,hs,heq,hn,hm⟩ := h.logs.min_level
  have hi (x : ℝ) (hx : x ∈ Icc (-T) T) (h₀ : P.level n e x = P.threshold n T e) :
      x ∈ Ioo (-T) T :=
    ⟨hx.1.lt_of_ne fun hx' => hl.not_ge (hx' ▸ (h₀.trans_le hn) : P.level n e (-T) ≤ 0),
      hx.2.lt_of_ne fun hx' => hr.not_ge (hx' ▸ (h₀.trans_le hn) : P.level n e T ≤ 0)⟩
  have he := h.logs.small
  have hit : (∃ t, P.Touch n δ T e t) ↔ P.threshold n T e ≤ P.H δ e := by
    constructor
    · rintro ⟨t,ht⟩
      exact (hm t ht.1).trans_eq ((h.level_eq t).mp ht.2.1).symm
    intro h₁
    obtain ⟨t,_,ht⟩ := h.first hs (by
      rw [P.f_level n δ he,heq]
      exact mul_nonneg he.le (sub_nonneg.mpr h₁))
    exact ⟨t,ht⟩
  refine ⟨⟨s,hi s hs heq,heq,h.stationary (hi s hs heq)
    (fun x hx => heq.trans_le (hm x hx)),hm⟩,hit,⟨?_,?_⟩,?_⟩
  · intro hstay
    by_contra! h₁
    obtain ⟨t,ht⟩ := hit.mpr h₁
    exact (hstay.2.1 _ ⟨(h.coord.mem ht.1).1.le,
      h.coord.2.2.2.1.monotoneOn ht.1 (right_mem_Icc.mpr h.logs.endpoints) ht.1.2⟩).ne
      ((h.eq ht.1).mp ht.2.1)
  · intro h₁
    refine h.stays (right_mem_Icc.mpr h.logs.endpoints) ?_
    intro x hx
    rw [P.f_level n δ he]
    exact mul_neg_of_pos_of_neg he (sub_neg.mpr (h₁.trans_le (hm x hx)))
  intro h₁ t ht
  have h₂ := ((h.level_eq t).mp ht.2.1).symm.trans h₁
  have ht' := hi _ ht.1 h₂
  refine ⟨h.stationary ht' (fun x hx => h₂.trans_le (hm x hx)),
    h.physical_peak ht' ht.2.1 ?_⟩
  intro x hx
  rw [P.f_level n δ he,h₁]
  exact mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr (hm x hx))

end Observed


namespace Regular
variable (h : P.Regular n)
include h

theorem negative (hn : Even n) : P.α n < 0 := by
  simpa only [hn.neg_one_pow,one_mul] using h.sign

theorem odd_sign (hn : Odd n) : 0 < P.α n := by
  simpa only [hn.neg_one_pow,neg_one_mul,neg_lt_zero] using h.sign

theorem observed (hc : P.Controlled) (hδ : 0 < δ) (hT : 0 < T)
    (ht : P.Coordinate n T (P.X n)) :
    ∃ M ≥ 1, Small fun e => P.Observed n δ T e M := by
  obtain ⟨M,hM,hg⟩ := h.log_data hc hT ht
  obtain ⟨C,_,hh⟩ := h.height hc hδ hT ht 0
  refine ⟨M,hM,?_⟩
  filter_upwards [hg,hh,h.early hc hδ (Ioo_subset_Ico_self (ht.left hT))] with e he he' he''
  exact observe hδ ht he he'' he'

theorem flat (hc : P.Controlled) (hδ : 0 < δ) (M : ℝ) :
    Tendsto (fun e => |e * P.H δ e| + e*M) (𝓝[>] 0) (𝓝 0) := by
  simpa only [H,abs_zero,zero_mul,zero_add] using
    (h.height_log hc hδ).abs.add (ScaleLimit.id_zero.mul_const M)

theorem endpoint_test (ho : P.Observed n δ T e M)
    (he : |e * P.H δ e| + e*M < |P.α n| * T^n) :
    (Odd n → ∃ t, P.Touch n δ T e t) ∧ (Even n → P.EvenTest n δ T e) := by
  have ht := ho.logs.small
  have hh (t) (ht' : t ∈ Icc (-T) T) : |e*P.logR n e t| ≤ e*M := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (ho.logs.value ht') ht.le
  constructor
  · intro hn
    rw [abs_of_pos (h.odd_sign hn)] at he
    have hr := right_mem_Icc.mpr ho.logs.endpoints
    obtain ⟨t,_,ht'⟩ := ho.first hr (by
      unfold f
      rw [mul_add]
      linarith only [he,neg_le_abs (e*P.H δ e),(neg_le_abs _).trans (hh T hr)])
    exact ⟨t,ht'⟩
  intro hn
  rw [abs_of_neg (h.negative hn)] at he
  have hl (t) (ht' : t ∈ Icc (-T) T) (hp : t^n = T^n) : 0 < P.level n e t := by
    rw [level,hp,sub_pos,lt_div_iff₀ ht]
    linarith only [he,abs_nonneg (e*P.H δ e),(le_abs_self _).trans (hh t ht')]
  exact ho.even_test (hl _ (left_mem_Icc.mpr ho.logs.endpoints) (hn.neg_pow _))
    (hl _ (right_mem_Icc.mpr ho.logs.endpoints) rfl)

theorem zeros_close (hc : P.Controlled) (hδ : 0 < δ) (M T : ℝ) (htol : 0 < tol) :
    Small fun e => P.LogData n T e M → ∀ t, P.Zero n δ T e t → |t| < tol := by
  have ha := abs_pos.mpr h.leading
  filter_upwards [(h.flat hc hδ M).eventually_lt_const
    (mul_pos ha (pow_pos htol n))] with e he
  intro hg t ht
  have h₀ := ht.2
  unfold f at h₀
  have h₁ : |P.α n| * |t|^n < |P.α n| * tol^n := by
    rw [← abs_pow,← abs_mul,eq_neg_of_add_eq_zero_left h₀,abs_neg,mul_add]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) he
    rw [abs_mul,abs_of_pos hg.small]
    exact mul_le_mul_of_nonneg_left (hg.value ht.1) hg.small.le
  exact lt_of_not_ge fun hh => h₁.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htol.le hh n) ha.le)

end Regular
end Contact
end ReturnLaws

