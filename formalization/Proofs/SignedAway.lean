module

public import Statement
public import Proofs.SignedTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Sign and reciprocal bounds away from the zeros of the current cosine -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Window
variable {ws : List (Window k)} {W : Window k} {C : ℝ} {P : ℝ → Line k}
local notation "F" => G.current k m (chainOrder k m)

omit hc in
theorem stable_sign {d R : ℝ} (hl : 0 < l) (hr : l < r) (hB : x ∈ Icc l r)
    (hb : 0 < β) (hd : β ≤ |d|) (hu : |d| ≤ 2)
    (he : |R - x*d| ≤ l*β/2) :
    Factor R (max (2*r+l*β/2) ((l*β/2)⁻¹)) ∧ 0 < R*d := by
  have hx : 0 < x := hl.trans_le hB.1
  have hp := mul_le_mul hB.1 hd hb.le hx.le
  have hq := mul_le_mul hB.2 hu (abs_nonneg _) (hl.trans hr).le
  have hs : |x*d| = x*|d| := by rw [abs_mul,abs_of_pos hx]
  have hm : l*β/2 ≤ |R| := by
    have h := abs_sub_abs_le_abs_sub (x*d) R
    rw [abs_sub_comm (x*d) R,hs] at h
    linarith
  have hn : R ≠ 0 := abs_pos.mp ((by positivity : 0 < l*β/2).trans_le hm)
  refine ⟨⟨hn,le_max_of_le_left ?_,le_max_of_le_right ?_⟩,?_⟩
  · have h := abs_sub_abs_le_abs_sub R (x*d)
    rw [hs] at h
    linarith
  · rw [abs_inv]
    exact inv_anti₀ (by positivity) hm
  rcases lt_or_gt_of_ne (abs_pos.mp (hb.trans_le hd)) with h|h
  · rw [abs_of_neg h] at hp
    exact mul_pos_of_neg_of_neg (by linarith [(abs_le.mp he).2,mul_pos hl hb]) h
  rw [abs_of_pos h] at hp
  exact mul_pos (by linarith [(abs_le.mp he).1,mul_pos hl hb]) h

theorem speed_limit : Tendsto (fun e => (chainScale k m e).η) (𝓝[>] 0) (𝓝[>] 0) := by
  refine (hc.powers.eta_limit.comp (rootParam_tendsto G.dim_pos)).congr' ?_
  filter_upwards [ScaleLimit.pos] with e he
  simp only [Function.comp_apply,powered_eq G.dim_pos m he]

theorem stable_response (hw : G.Choice m ws) (hb : 0 < β) :
    ∃ M > 0, Small fun e => β ≤ |G.oscillation m ws e| →
      Factor (G.response m a b e) M ∧ 0 < G.response m a b e * G.oscillation m ws e := by
  obtain ⟨l,hl,r,hr,C,hC,h⟩ := hc.response_law hw
  have ht := (hc.speed_limit.mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at ht
  refine ⟨max (2*r+l*β/2) ((l*β/2)⁻¹),lt_max_of_lt_right (by positivity),?_⟩
  filter_upwards [h, ht.eventually (gt_mem_nhds (by positivity : 0 < l*β/2))] with e he ht hd
  obtain ⟨B,hB,hR⟩ := he
  refine stable_sign hl hr hB hb hd ?_ (hR.trans ht.le)
  rcases hw with ⟨_,rfl⟩ | ⟨_,W,rfl,_⟩
  · norm_num [Graded.oscillation,Window.oscillation]
  simp only [Graded.oscillation,Window.oscillation,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,cosine,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem response_away (W : Window k) (hb : 0 < β) :
    ∃ M > 0, Small fun e => G.AwayFromZeros m β e W → Factor (G.response m a b e) M := by
  rcases lt_or_gt_of_ne hc.corner_ne with hn|hp
  · by_cases hw : G.OnePair m W
    · obtain ⟨M,hM,hh⟩ := hc.stable_response (.inr ⟨hn,W,rfl,hw⟩) (mul_pos two_pos hb)
      refine ⟨M,hM,?_⟩
      filter_upwards [hh] with e he hd
      have h := (hd.resolve_left hn.not_gt).2.2
      refine (he ?_).1
      simp only [Graded.oscillation,Window.oscillation,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one,cosine,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left h two_pos.le
    exact ⟨1,one_pos,Eventually.of_forall fun _ h =>
      (hw (h.resolve_left hn.not_gt).2.1).elim⟩
  obtain ⟨M,hM,hh⟩ := hc.stable_response (.inl ⟨hp,rfl⟩) one_pos
  exact ⟨M,hM,hh.mono fun _ he _ => (he (by simp [Graded.oscillation,Window.oscillation])).1⟩

end Chain

end Graded
end ReturnLaws
