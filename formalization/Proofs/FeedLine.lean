module

public import Statement
public import Proofs.FeedChannel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Tracking a prescribed leading vector in the moving frame -/

open Lyapunov
namespace Moving.Frame
variable {n : ℕ} {F : Frame n} {a b c e C M x : ℝ} {y : ℝ → Vec n}

theorem initial_row (h : F.Regular a b 1) (hy : ‖y a - c • F.V a‖ ≤ C*e) :
    |F.amp y a - c| ≤ ‖F.L a‖ * C * e := by
  have hh := (F.L a).le_of_opNorm_le_of_le (le_refl _) hy
  rw [map_sub,map_smul,h.test _ (left_mem_Icc.mpr h.span.le),smul_eq_mul,mul_one,
    Real.norm_eq_abs,← mul_assoc] at hh
  exact hh

theorem initial_perp (h : F.Regular a b 1) (hy : ‖y a - c • F.V a‖ ≤ C*e) :
    ‖F.perp y a‖ ≤ (1+‖F.L a‖*‖F.V a‖)*C*e := by
  have hh := F.perp_bound (fun t => y t - c • F.V t) a
  have ht : F.perp (fun t => y t - c • F.V t) a = F.perp y a := by
    simp only [perp,amp,map_sub,map_smul,h.test _ (left_mem_Icc.mpr h.span.le),
      smul_eq_mul,mul_one,sub_smul]
    abel
  rw [ht] at hh
  rw [mul_assoc _ C e]
  exact hh.trans (mul_le_mul_of_nonneg_left hy (by positivity))

theorem Regular.track (h : F.Regular a b 1) (c : ℝ) (hc : 0 < C) :
    ∃ L > 0, Small fun e => ∀ y, F.Flow y a b 1 e → ‖y a - c • F.V a‖ ≤ C*e →
      ∀ x ∈ Icc a b, ‖y x - c • F.V x‖ ≤ L*e := by
  obtain ⟨K,hK,hk⟩ := h.channel
  obtain ⟨M,hm,hv⟩ := h.vector_bound
  let A := ‖F.L a‖ * C
  let B := (1+‖F.L a‖*‖F.V a‖)*C
  let Q := |c| + A + B
  let L := Channel.drift a b K Q
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hl : 0 < L := Channel.drift_pos h.span.le hK.pos hq
  refine ⟨L + (L+A)*M,by positivity,?_⟩
  filter_upwards [hk,ScaleLimit.mul_small (Lyapunov.cost a b K) (by norm_num : (0:ℝ) < 1/8)]
    with e hs he y hy hi x hx
  have hz := hs.2.2 _ hy
  have h₀ : |F.amp y a - c| ≤ A*e := initial_row h hi
  have h₁ : |F.amp y a| ≤ Q := by
    have hh := abs_add_le (F.amp y a - c) c
    rw [sub_add_cancel] at hh
    unfold Q; linarith only [hh,h₀,hb,mul_le_of_le_one_right ha hs.1]
  have h₂ : ‖F.perp y a‖ ≤ Q*e :=
    (initial_perp h hi).trans (mul_le_mul_of_nonneg_right
      (show B ≤ Q from le_add_of_nonneg_left (by positivity)) hz.small.le)
  have ht := hz.track hs.1 he.le hq h₁ h₂ hx
  have hp : |F.amp y x-c| ≤ (L+A)*e := by
    rw [add_mul]
    exact (abs_sub_le _ (F.amp y a) _).trans (add_le_add
      ((le_add_of_nonneg_right (norm_nonneg _)).trans ht) h₀)
  have hu : ‖y x - F.amp y x • F.V x‖ ≤ L*e :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans ht
  rw [add_mul,mul_right_comm (L+A)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F.amp y x • F.V x) _).trans
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact add_le_add hu (mul_le_mul hp (hv x hx) (norm_nonneg _) ((abs_nonneg _).trans hp))

end Moving.Frame
end ReturnLaws
