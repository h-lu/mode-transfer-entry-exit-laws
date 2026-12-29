module

public import Statement
public import Proofs.WindowCarrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The single-window conversion on every incident unit line -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

namespace Family
variable (h : W.Family F)
include h

theorem valid_now : ∀ᶠ q in approach, W.Valid (F q.1) q.2 := by
  obtain ⟨𝒦,hK,hm⟩ := h.compact
  filter_upwards [hm.filter_mono approach_le,h.valid_of_turns.filter_mono approach_le] with q hu hv
  exact hv (hK.1 _ hu).2

theorem carriers : ∃ K > 0, ∀ᶠ q in approach,
    ‖W.input (F q.1)‖ ≤ K ∧ ‖W.output (F q.1)‖ ≤ K := by
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and h.bases).exists
  obtain ⟨D,hd⟩ := (Graded.block_cost n 2).exists
  have hp := hd.pos
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [hk] with q hc
  have ha := (hc W.a (left_mem_Icc.mpr h.span.le)).2.base
  have hb := (hc W.b (right_mem_Icc.mpr h.span.le)).1.base
  have hi : ‖insertAt n 2 0‖ ≤ D := (le_add_of_nonneg_right (norm_nonneg _)).trans hd.sew
  constructor
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hd.fst ha (norm_nonneg _) hp.le)
  rw [mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hb hi (norm_nonneg _) hK.le)

theorem pass : ∃ C > 0, ∀ᶠ q in approach, ∀ p : ℝ → Line n,
    LineAt (F q.1) p W.a → LineAt (F q.1) p W.b →
    ‖flow (F q.1) q.2 W.b W.a (p W.a).r -
      (W.cosine (F q.1) q.2 * W.gain (F q.1) q.2 p) • (p W.b).r‖ ≤ C*q.2 := by
  obtain ⟨K,hK,hk⟩ := h.carriers
  obtain ⟨M,hM,hm⟩ := h.endpoint
  obtain ⟨C,hC,hc⟩ := h.end_approx
  refine ⟨M+K*C*K,by positivity,?_⟩
  filter_upwards [hk,hm,hc,h.regular,h.fixed_action,(h.reduction 3).filter_mono approach_le]
    with q hu hv hd hi hl hr p hs ht
  have ha := hr.2 _ (left_mem_Icc.mpr h.span.le)
  have hb := hr.2 _ (right_mem_Icc.mpr h.span.le)
  have hp := hv.apply_diff (p W.a).r
  rw [hs.2,mul_one] at hp
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W.endpoint (F q.1) q.2 (p W.a).r) _).trans
  rw [add_mul]
  apply add_le_add hp
  rw [hi.incident h.span.le ha hs.1.1,← outgoing ha hb hl hs ht]
  exact (carrier_error hu.1 hu.2 hs.2 hd).trans_eq (by ring)

theorem gains : ∃ C > 0, ∀ᶠ q in approach, ∀ p : ℝ → Line n,
    LineAt (F q.1) p W.a → LineAt (F q.1) p W.b →
      W.p W.a (p W.a).r ≠ 0 ∧ W.p W.b (p W.b).r ≠ 0 ∧
      Factor (W.gain (F q.1) q.2 p) C ∧
        (0 < W.p W.a (p W.a).r → 0 < W.p W.b (p W.b).r → 0 < W.gain (F q.1) q.2 p) := by
  obtain ⟨C,hC,hla,hlb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((h.amplitude (left_mem_Icc.mpr h.span.le)).and
      (h.amplitude (right_mem_Icc.mpr h.span.le)))).exists
  obtain ⟨M,hM,hm⟩ := h.strength_bound
  refine ⟨M*C*C,by positivity,?_⟩
  filter_upwards [hla,hlb,hm] with q hl hr hu p hs ht
  have ha := hl _ _ hs
  have hb := hr _ _ ht
  exact ⟨ha.ne,hb.ne,(hu.2.mul ha).div hb,fun hv hw => div_pos (mul_pos hu.1 hv) hw⟩

end Family

end Window
end ReturnLaws
