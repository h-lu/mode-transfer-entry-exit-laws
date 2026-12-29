module

public import Statement
public import Proofs.CornerScaling
public import Proofs.WindowCurrent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Full decay power of the displacement at both finite scaled boundaries -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem eta_tends :
    Tendsto (fun e => (chainScale k m e).η) (𝓝[>] 0) (𝓝[>] 0) := by
  apply (hc.powers.eta_limit.comp (rootParam_tendsto G.dim_pos)).congr'
  filter_upwards [ScaleLimit.pos] with e he
  simp only [Function.comp_def,powered_eq G.dim_pos m he]

theorem alpha_tends :
    Tendsto (fun e => (chainScale k m e).α) (𝓝[>] 0) (𝓝 0) := by
  have hd := ((rootParam_tendsto G.dim_pos).mono_right nhdsWithin_le_nhds).pow m
  rw [zero_pow (show m ≠ 0 by have := hc.powers.start; omega)] at hd
  apply hd.congr'
  filter_upwards [ScaleLimit.pos] with e he
  rw [← powered_eq G.dim_pos m he]
  rfl

theorem power_error :
    Small fun e => 0 < (chainScale k m e).α ∧
      (chainScale k m e).α ^ k ≤ (chainScale k m e).η := by
  apply powered_small (P := fun S => 0 < S.α ∧ S.α^k ≤ S.η) G.dim_pos
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [powered_eta hc.powers.slow hr.1]
  change 0 < r ^ m ∧ (r ^ m)^k ≤ r^(k-2*m)
  rw [← pow_mul]
  exact ⟨pow_pos hr.1 _,pow_le_pow_of_le_one hr.1.le hr.2.le
    ((Nat.sub_le k _).trans (Nat.le_mul_of_pos_left k hc.powers.start))⟩

theorem small_gap_tail :
    ∃ R ≥ 1, ∃ C > 0, ∀ t : ℝ, R ≤ |t| → |G.smallGap m t| * |t|^k ≤ C := by
  obtain ⟨R,hR,C,hC,he⟩ := hc.deviation_tail
  refine ⟨R,hR,C,hC,fun t ht => ?_⟩
  have hp := zero_lt_one.trans_le (hR.trans ht)
  have hh := (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm
    (G.leading m t - ↑(G.envelope t))) (pow_nonneg hp.le (k-1))).trans (he t ht)
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  rw [smallGap,hc.absc_eq,abs_div,abs_abs,← pow_sub_one_mul G.dim_pos.ne',
    ← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hp.ne']
  exact hh

theorem uniform_small_gap (hh : 0 < h) :
    ∃ C > 0, Small fun e =>
      let S := chainScale k m e
      ∀ t, h ≤ |t| * S.α → |G.smallGap m t| ≤ C*S.η := by
  obtain ⟨R,hR,C,hC,hg⟩ := hc.small_gap_tail
  have hn : 0 < R := zero_lt_one.trans_le hR
  refine ⟨C/h^k,by positivity,?_⟩
  have hl := (hc.alpha_tends.const_mul R)
  rw [mul_zero] at hl
  filter_upwards [hc.power_error,hl.eventually (gt_mem_nhds hh)] with e he h₁ S t ht
  have ht' : R ≤ |t| := le_of_mul_le_mul_right (h₁.le.trans ht) he.1
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hh _)]
  calc
    _ ≤ |G.smallGap m t| * (|t| * (chainScale k m e).α)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le ht _) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul (hg t ht') he.2 (pow_nonneg he.1.le _) hC.le

end Chain

end Graded
end ReturnLaws
