module

public import Statement
public import Proofs.ExcursionPairs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The prescribed constant-gap example for arbitrarily many meetings -/

namespace Excursion
variable {e W s t : ℝ}

theorem constant_mass (he : 0 < e) (hw : 0 < W) :
    ((∫ _ in s..t, e/W) ≤ e) ↔ t-s ≤ W := by
  rw [intervalIntegral.integral_const,smul_eq_mul,← mul_div_assoc,div_le_iff₀ hw,mul_comm e]
  exact mul_le_mul_iff_of_pos_right he

theorem constant_width (he : 0 < e) (hw : 0 < W) (hw' : W ≤ 1) :
    pairWidth 0 1 e (excursion (fun _ => e/W)).rate = W := by
  rw [pair_width (fun _ _ => (div_pos he hw).le) zero_le_one he.le]
  apply le_antisymm
  · exact width_le zero_le_one he.le (fun _ _ _ _ h => (constant_mass he hw).mp h)
  · simpa only [sub_zero] using le_width (g := fun _ => e/W) (left_mem_Icc.mpr zero_le_one)
      ⟨hw.le,hw'⟩ ((constant_mass he hw).mpr (by simp))

theorem constant_area (he : 0 < e) (hw : 0 < W) (hw' : W ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (t/4)^2 * Real.exp (-1) * W ≤ area (t/2) t e (fun _ => e/W) := by
  have h := area_strip (s := t/2) (t := t) (g := fun _ => e/W) continuousOn_const
    (fun _ _ => (div_pos he hw).le) he (show 3*t/4 ∈ Icc (t/2) t from
      ⟨by linarith,by linarith⟩) (show 0 ≤ t/4*W by positivity)
  have h1 : t/4*W ≤ t/4 := mul_le_of_le_one_right (by positivity) hw'
  have h2 : t/4*W ≤ W := mul_le_of_le_one_left hw.le (by linarith)
  apply le_trans _ (h (fun x hx => ⟨by linarith [hx.2],(constant_mass he hw).mpr
    (by linarith)⟩))
  exact le_of_eq (by ring)


theorem constant_amp (p : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ c > 0, ∀ e > 0, ∀ W ∈ Icc e (1/2 : ℝ),
      c * W^((p+1)/2) ≤ amp (fun _ => e/W) e 0 p 0 t := by
  induction p using Nat.twoStepInduction generalizing t with
  | zero => exact ⟨1,one_pos,fun e _ W _ => by simp⟩
  | one =>
    refine ⟨t * Real.exp (-1),by positivity,fun e he W hW => ?_⟩
    have hw := he.trans_le hW.1
    have htw := mul_le_of_le_one_right ht.le (show W ≤ 1 by linarith [hW.2])
    have h0 : (0:ℝ) ≤ t*W := (mul_pos ht hw).le
    have hm : (∫ _ in (0:ℝ)..t*W, e/W) ≤ e := (constant_mass he hw).mpr (by
      rw [sub_zero]
      exact mul_le_of_le_one_left hw.le ht')
    rw [amp_start]
    apply le_trans _ (toRight_mono (g := fun _ => e/W) continuousOn_const e ⟨h0,htw⟩)
    apply le_trans _ (toRight_lower continuousOn_const (fun _ _ => (div_pos he hw).le)
      he h0 hm)
    norm_num
    exact le_of_eq (by ring)
  | more p ih _ =>
    obtain ⟨c,hc,h⟩ := ih (show 0 < t/2 by positivity) (by linarith)
    refine ⟨(t/4)^2 * Real.exp (-1) * c, by positivity, fun e he W hW => ?_⟩
    have hw := he.trans_le hW.1
    have hi : t/2 ∈ Icc 0 t := ⟨by positivity,by linarith⟩
    apply le_trans _ (amp_pair (g := fun _ => e/W) continuousOn_const e
      (left_mem_Icc.mpr ht.le) hi (right_mem_Icc.mpr hi.2) p)
    apply le_trans _ (mul_le_mul (constant_area he hw (by linarith [hW.2]) ht ht')
      (h e he W hW) (by positivity) (area_nonneg _ _ hi.2))
    rw [show (p+2+1)/2 = (p+1)/2 + 1 by omega,pow_succ]
    exact le_of_eq (by ring)

theorem constant_sharp (p : ℕ) :
    ∃ c > 0, ∀ e > 0, ∀ W ∈ Icc e (1/2 : ℝ),
      let D := excursion (fun _ => e/W)
      pairWidth 0 1 e D.rate = W ∧
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc s 1, c*W^((p+1)/2) ≤ ‖D.M e p t s‖ := by
  obtain ⟨c,hc,h⟩ := constant_amp p one_pos le_rfl
  refine ⟨c,hc,fun e he W hW => ?_⟩
  have hw := he.trans_le hW.1
  exact ⟨constant_width he hw (by linarith [hW.2]),0,left_mem_Icc.mpr zero_le_one,
    1,right_mem_Icc.mpr zero_le_one,(h e he W hW).trans (le_coefficient
      (g := fun _ => e/W) continuousOn_const (fun _ _ => (div_pos he hw).le) e
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) p 0)⟩

end Excursion
end ReturnLaws
