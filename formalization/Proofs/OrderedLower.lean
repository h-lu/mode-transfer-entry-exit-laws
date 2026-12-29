module

public import Statement
public import Proofs.ExampleArea

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Fixed-section lower bounds for the coefficients and the remainder -/

namespace FiniteOrder
open Excursion
variable {r m p : ℕ} {e : ℝ}

theorem jump_even (r m : ℕ) (e : ℝ) :
    jumpScale r e (2*m) = (lengthScale r e ^ 2 * logFactor r e)^m := by
  rw [jump_as_scale,widthScale,show (2*m)%2 = 0 by omega,show (2*m)/2 = m by omega,
    pow_zero,one_mul]

theorem jump_odd (r m : ℕ) (e : ℝ) :
    jumpScale r e (2*m+1) = lengthScale r e * (lengthScale r e ^ 2 * logFactor r e)^m := by
  rw [jump_as_scale,widthScale,show (2*m+1)%2 = 1 by omega,show (2*m+1)/2 = m by omega,pow_one]

def evenK (r m : ℕ) := pairC m * lowerK r ^ m

theorem evenK_pos (r m : ℕ) : 0 < evenK r m :=
  mul_pos (pairC_pos _) (pow_pos (lowerK_pos _) _)

theorem lower_even (r m : ℕ) (he : 0 < e) (hh : lengthScale r e ≤ 1/2)
    (hl : 4 * Real.log 2 ≤ logScale e) (hl' : 1 ≤ logScale e) :
    evenK r m * jumpScale r e (2*m) ≤
      amp (exampleGap r) e (-1) (2*m) 0 (-(lengthScale r e)) := by
  have hp := length_pos r he
  have hL := one_pos.trans_le (logFactor_ge r hl')
  have kp := lowerK_pos r
  have h := lower_area r he hh hl
  rw [evenK,jump_even,mul_assoc,← mul_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h m) (pairC_pos m).le).trans
  exact even_lower (example_cont r) (example_nn r) he (left_mem_Icc.mpr (by norm_num))
    ⟨by linarith,by linarith⟩ _

theorem example_lower (r p : ℕ) :
    ∃ c > 0, ∃ j : Fin 2, Small fun e =>
      c * jumpScale r e p ≤ amp (exampleGap r) e (-1) p j 0 := by
  have hab : (-1:ℝ) ≤ 0 := by norm_num
  have ev : Small fun e => 0 < e ∧ lengthScale r e ≤ 1/2 ∧
      4 * Real.log 2 ≤ logScale e ∧ 1 ≤ logScale e := by
    unfold Small
    filter_upwards [self_mem_nhdsWithin,
      (length_small r).eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
      logScale_tendsto.eventually (eventually_ge_atTop (4 * Real.log 2)),
      logScale_tendsto.eventually (eventually_ge_atTop 1)]
      with e he hh hl hl' using ⟨he,hh.le,hl,hl'⟩
  let m := p/2
  rcases show p = 2*m ∨ p = 2*m+1 by unfold m; omega with h|h
  · refine ⟨evenK r m,evenK_pos _ _,0,?_⟩
    apply Eventually.mono ev
    rintro e ⟨he,hh,hl,hl'⟩
    have hp := length_pos r he
    rw [h]
    exact (lower_even r m he hh hl hl').trans
      (amp_mono (example_cont r) e (left_mem_Icc.mpr hab) _
        ⟨by linarith,by linarith⟩ (right_mem_Icc.mpr hab) (by linarith))
  refine ⟨Real.exp (-1) * evenK r m,mul_pos (Real.exp_pos _) (evenK_pos _ _),1,?_⟩
  apply Eventually.mono ev
  rintro e ⟨he,hh,hl,hl'⟩
  have hp := length_pos r he
  have hi : -lengthScale r e ∈ Icc (-1 : ℝ) 0 := ⟨by linarith,by linarith⟩
  rw [h]
  apply le_trans _ (amp_last (example_cont r) e (left_mem_Icc.mpr hab) hi
    (right_mem_Icc.mpr hi.2) _)
  apply le_trans _ (mul_le_mul (final_interval r he (by linarith))
    (lower_even r m he hh hl hl') (mul_nonneg (evenK_pos _ _).le (jump_nonneg r he hl' _))
    (fromLeft_nonneg _ _ hi.2))
  rw [jump_odd,jump_even]
  exact le_of_eq (by ring)


theorem sharp (r p : ℕ) :
    let D := excursion (exampleGap r)
    ∃ c > 0, Small fun e =>
      c * jumpScale r e p ≤ ‖D.M e p 0 (-1)‖ ∧
      c * jumpScale r e (p+1) ≤ ‖D.tail e p 0 (-1)‖ := by
  intro D
  obtain ⟨c,hc,j,hj⟩ := example_lower r p
  obtain ⟨d,hd,i,hi⟩ := example_lower r (p+1)
  refine ⟨min c d,lt_min hc hd,?_⟩
  unfold Small at *
  filter_upwards [self_mem_nhdsWithin,logScale_tendsto.eventually (eventually_ge_atTop 1),
    hj,hi] with e he hl h1 h2
  have hab : (-1:ℝ) ≤ 0 := by norm_num
  have hs := left_mem_Icc.mpr hab
  have ht := right_mem_Icc.mpr hab
  have nn := jump_nonneg r (show 0 < e from he) hl
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (nn p)).trans
    (h1.trans (le_coefficient (example_cont r) (example_nn r) e hs ht p j)),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (nn (p+1))).trans
      (h2.trans (le_tail (example_cont r) (example_nn r) he hs ht p i))⟩

end FiniteOrder
end ReturnLaws
