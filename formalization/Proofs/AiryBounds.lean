module

public import Statement
public import Proofs.AiryError

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform column bounds through the entire turning layer -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

theorem unit_window (hn : n ≤ 1) :
    ∃ K > 0, ∀ z ∈ Icc (-1:ℝ) 1, |aNorm n z| ≤ K ∧ |bNorm n z| ≤ K := by
  have ha : Continuous (ai n) := by
    interval_cases n
    · exact ai_equation.continuous
    exact ai_equation.slope_continuous
  have hb : Continuous (bi n) := by
    interval_cases n
    · exact bi_equation.continuous
    exact bi_equation.slope_continuous
  have hc : Continuous (aNorm n) := rise_cts.rexp.mul ha
  have hd : Continuous (bNorm n) := rise_cts.neg.rexp.mul hb
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.abs.max hd.abs).continuousOn
  refine ⟨max 1 M,lt_max_of_lt_left one_pos,fun z hz => max_le_iff.mp ?_⟩
  exact (le_abs_self _).trans ((hm z hz).trans (le_max_right ..))

theorem width_compare (hn : n ≤ 1) (hr : 0 < r) (hu : r ≤ u) (hv : u ≤ 2*r) :
    amp n r ≤ 2 * amp n u := by
  have ht := hr.trans_le hu
  interval_cases n
  · rw [amp_zero,amp_zero,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hr ht,one_mul]
    exact hv
  rw [amp_one hr,amp_one ht]
  linarith

theorem column_bounds (hn : n ≤ 1) :
    ∃ C > 0, ∀ h > 0, ∀ z,
      |colA n h z| ≤ C * amp n (fourth z + h) ∧
      |colB n h z| ≤ C * amp n (fourth z + h) := by
  obtain ⟨K,hk,hh⟩ := unit_window hn
  let M := max K (1+expense n)
  have hm := hk.trans_le (le_max_left K (1+expense n))
  refine ⟨2*M,by positivity,fun h hp z => ?_⟩
  have hz := fourth_nonneg z
  have hb {p v : ℝ} (hv : 0 < v) (hu : v ≤ fourth z+h) (hw : fourth z+h ≤ 2*v)
      (h₀ : 0 ≤ p) (ht : p ≤ M) ⦃A : ℝ⦄ (he : A ≤ amp n v * p) :
      A ≤ 2*M * amp n (fourth z + h) := by
    apply he.trans
    exact (mul_le_mul (width_compare hn hv hu hw) ht h₀
      (by have := amp_pos n (add_pos_of_nonneg_of_pos hz hp); positivity)).trans_eq (by ring)
  rcases le_total (fourth z) h with hs|hs
  · have hx : z/h^4 ∈ Icc (-1:ℝ) 1 := by
      rw [mem_Icc,← abs_le,abs_div,abs_of_pos (pow_pos hp 4),div_le_one (pow_pos hp _),
        ← fourth_pow]
      exact pow_le_pow_left₀ hz hs _
    obtain ⟨ha,hd⟩ := hh _ hx
    have hv := hb hp (le_add_of_nonneg_left hz) (by linarith only [hs]) hk.le
      (le_max_left K (1+expense n))
    rw [colA,colB,abs_mul,abs_mul,abs_of_pos (amp_pos n hp)]
    exact ⟨hv (mul_le_mul_of_nonneg_left ha (amp_pos n hp).le),
      hv (mul_le_mul_of_nonneg_left hd (amp_pos n hp).le)⟩
  have ht : z ≠ 0 := by
    rintro rfl
    rw [fourth_zero] at hs
    exact hp.not_ge hs
  have he := scaled_error hn hp ht
  have hl := leads n z (fourth z/h)
  have hv := hb (hp.trans_le hs) (le_add_of_nonneg_right hp.le) (by linarith only [hs])
    (add_pos one_pos (expense_pos n)).le (le_max_right K _)
  exact ⟨hv (far_size hp hs he.1 hl.1),hv (far_size hp hs he.2 hl.2)⟩

end Airy
end ReturnLaws
