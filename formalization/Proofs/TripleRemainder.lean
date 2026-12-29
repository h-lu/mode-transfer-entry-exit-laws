module

public import Statement
public import Proofs.TripleRaw
public import Proofs.TripleFine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Summing the duration bound for every path after the two jumps -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
variable {f l : ℝ}
variable {C Q : ℝ}

def rawTail (B : Op 3) (v e d : ℝ) := (D B v e d - partialD B v e d 2) / barrier e d

theorem raw_sum (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (hd : |d| ≤ 1/4)
    (hs : (system B d).Series (-2) v e) :
    HasSum (fun p : ℕ => raw B e d (p+3) 2 v) (rawTail B v e d) := by
  have ht := right_mem_Icc.mpr (entry_lt hv).le
  have h := (hs.2.2.2.2.2 _ (left_mem_Icc.mpr (entry_lt hv).le) _ ht).1
  have hh := (observe 2 input).hasSum (Blocks.tail_hasSum h 2)
  rw [Blocks.tail,map_sub,observe_apply,observe_apply] at hh
  rw [rawTail,partialD_eq,D]
  apply (hh.div_const (barrier e d)).congr_fun
  intro p
  change _ = coeff B e d (p+3) 2 v / barrier e d
  rw [coeff_eq hB hv' hd e _ _ ht,gauge_end hd hv,raw_final]
  exact (mul_div_cancel_left₀ _ (barrier_pos e d).ne').symm

theorem tail_diff (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (he : 0 < e) (hd : |d| ≤ 1/4) (hf : |f| ≤ 1/4) (hdf : d ≤ f)
    (hs : (system B d).Series (-2) v e) (ht : (system B f).Series (-2) v e)
    (hu : (system (unsigned B) f).Series (-2) v e) :
    |rawTail B v e f - rawTail B v e d| ≤ diffK e d f v * rawTail (unsigned B) v e f := by
  rw [← Real.norm_eq_abs]
  apply ((raw_sum hB hv hv' hf ht).sub (raw_sum hB hv hv' hd hs)).norm_le_of_bounded
    ((raw_sum hB.unsigned hv hv' hf hu).mul_left (diffK e d f v))
  intro p
  rw [Real.norm_eq_abs]
  exact raw_diff B he hdf (p+3) 2 (entry_lt hv).le

def tailK (B : Op 3) (Q C : ℝ) :=
  (2*C^5 + thirdK B Q + |loopCoefficient B|)*Real.exp Q

theorem tailK_pos (B : Op 3) (Q : ℝ) (hC : 0 < C) : 0 < tailK B Q C := by
  have := thirdK_nonneg B Q
  unfold tailK
  positivity

theorem Window.precision_le (w : Window Q e d) : precision e d ≤ Real.sqrt e ^ 3 :=
  div_le_self (by positivity) (one_le_pow₀ w.large)

theorem Window.sum_bound (w : Window Q e d) (hB : Coupled B)
    (hv : b 0 < v) (hv' : v ≤ 0.64) (hC : 0 < C)
    (h : (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True) :
    |D B v e d - partialD B v e d 2| ≤
      (2*C^5 + thirdK B Q + |loopCoefficient B|)*Real.sqrt e ^ 3 := by
  have h₁ := (w.after_three hC hv h).convert_scale (by positivity) w.precision_le
  have h₂ := (w.third_term hB hv hv').convert_scale (thirdK_nonneg _ _) w.precision_le
  have h₃ : |Real.sqrt e ^ 3 * loopCoefficient B / z e d| ≤
      |loopCoefficient B| * Real.sqrt e ^ 3 := by
    rw [abs_div,abs_of_pos w.zpos,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt e ^ 3),
      mul_comm]
    exact div_le_self (by positivity) w.large
  have h₄ := (abs_sub_le (D B v e d) (partialD B v e d 3) (partialD B v e d 2)).trans
    (add_le_add h₁.bound le_rfl)
  rw [third hB hv hv' w.dabs,add_sub_cancel_left] at h₄
  have h₅ := abs_sub_le (barrier e d * path B e d 3 2 v)
    (Real.sqrt e ^ 3 * loopCoefficient B / z e d) 0
  rw [sub_zero,sub_zero] at h₅
  linarith only [h₄,h₅,h₂.bound,h₃]

theorem Window.raw_bound (w : Window Q e d) (hB : Coupled B)
    (hv : b 0 < v) (hv' : v ≤ 0.64) (hC : 0 < C)
    (h : (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True) :
    rawTail B v e d ≤ tailK B Q C * e := by
  have hc := thirdK_nonneg B Q
  have he := w.pos
  have h₁ := w.sum_bound hB hv hv' hC h
  rw [rawTail,div_le_iff₀ (barrier_pos _ _),tailK,w.barrier_q]
  apply ((le_abs_self _).trans h₁).trans
  rw [pow_succ (Real.sqrt e) 2,Real.sq_sqrt he.le]
  have hg := mul_le_mul_of_nonneg_right w.exp_q' (Real.exp_pos (-q e d)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hg
  linarith only [mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (2*C^5 + thirdK B Q + |loopCoefficient B|) * e * Real.sqrt e by positivity)]

theorem tail_uniform (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (Q : ℝ) :
    ∃ K > 0, Small fun e => ∀ d f, Window Q e d → Window Q e f → d ≤ f →
      |rawTail B v e f - rawTail B v e d| ≤ K * (f-d) := by
  obtain ⟨C,hC,hs⟩ := series_bounds (unsigned B) hv hv'
  obtain ⟨_,_,hs'⟩ := series_bounds B hv hv'
  have hk := tailK_pos (unsigned B) Q hC
  refine ⟨3*tailK (unsigned B) Q C,by positivity,?_⟩
  filter_upwards [hs,hs'] with e he h d f wd wf hdf
  obtain ⟨hu,hb⟩ := he f wf.dabs
  apply (tail_diff hB hv hv' wd.pos wd.dabs wf.dabs hdf
    (h d wd.dabs).1 (h f wf.dabs).1 hu).trans
  apply (mul_le_mul_of_nonneg_left (wf.raw_bound hB.unsigned hv hv' hC hb)
    (diffK_nonneg wd.pos hdf (entry_lt hv).le)).trans
  rw [diffK,mul_comm (tailK _ _ _) e,← mul_assoc,div_mul_cancel₀ _ wd.pos.ne']
  linarith only [mul_le_mul_of_nonneg_right (show v+2 ≤ 3 by linarith)
    (mul_nonneg (sub_nonneg.mpr hdf) hk.le)]

end Triple
end ReturnLaws
