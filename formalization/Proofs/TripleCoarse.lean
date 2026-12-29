module

public import Statement
public import Proofs.TripleScaling
public import Proofs.TripleContinuity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The uniform two-path formula -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian

def cutK (B : Op 3) := |mat B 2 0| * 32 + |P B| * (48 * N)

theorem cutK_nonneg (B : Op 3) : 0 ≤ cutK B := by
  have := N_pos
  unfold cutK
  positivity

theorem coarse_cut (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hd : |d| ≤ 1/4) (he : 0 < e) (hs : Real.sqrt e ≤ 1/2) :
    |partialD B v e d 2 - coarse B e d| ≤ cutK B * Real.sqrt e ^ 3 := by
  have h₁ := direct_error hv hd he hs
  have h₂ := middle_error hv hd he hs
  rw [ordered_cdf] at h₂
  have eq : partialD B v e d 2 - coarse B e d =
      mat B 2 0 * (barrier e d * one e d 2 v - barrier e d * (Real.sqrt e * Real.sqrt Real.pi)) +
      P B * (barrier e d * two e d 1 2 v - Real.exp ((max (-d) 0)^2/e) *
        (e*(2*Real.pi*cdf (Real.sqrt 2*z e d)))) := by
    rw [first_two hB hv hv' hd,coarse,directTerm,viaMiddle,barrier]
    ring
  rw [eq,cutK,add_mul,mul_assoc |mat B 2 0|,mul_assoc |P B|]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
  have hn := N_pos
  refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (by linarith) (by decide)) (by positivity)

theorem small_cut : Small fun e => Real.sqrt e ≤ 1/2 := by
  filter_upwards [(length_small 1).eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with e h
  rw [← root_scale]
  exact h.le

theorem coarse_expansion (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) :
    ∃ C > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 →
      (system B d).Series (-2) v e ∧ S d (b d) = 0 ∧
      |D B v e d - coarse B e d| ≤ C * Real.sqrt e ^ 3 * logScale e := by
  obtain ⟨K,hK,h⟩ := series_bounds B hv hv'
  have hc := cutK_nonneg B
  refine ⟨2*K^4 + cutK B,by positivity,?_⟩
  filter_upwards [h,root_regime,small_cut] with e hs r hh d hd
  obtain ⟨h₁,h₂⟩ := hs d hd
  refine ⟨h₁,S_b hd,?_⟩
  rw [add_mul,add_mul]
  exact (abs_sub_le _ (partialD B v e d 2) _).trans
    (add_le_add (coarse_tail hv h₂) ((coarse_cut hB hv hv' hd r.pos hh).trans
      (le_mul_of_one_le_right (by positivity) r.log)))

theorem exp_logScale (he : 0 < e) :
    Real.exp (-(logScale e/2)) = Real.sqrt e := by
  rw [logScale_eq,neg_div,neg_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos he]
  congr 1
  ring

theorem pos_terms (B : Op 3) (he : 0 < e) (hd : 0 ≤ d) :
    directTerm B e d = e * (Real.sqrt Real.pi * mat B 2 0 * Real.exp (-q e d)) ∧
    viaMiddle B e d = e * (2 * Real.pi * P B * cdf (Real.sqrt 2*z e d)) := by
  have heq : Real.exp (-(d^2)/e) = Real.exp (-q e d) * Real.sqrt e := by
    rw [← exp_logScale he,← Real.exp_add,q,z,div_pow,Real.sq_sqrt he.le]
    congr 1
    ring
  constructor
  · rw [directTerm,max_eq_left hd,heq]
    linear_combination Real.sqrt Real.pi * mat B 2 0 * Real.exp (-q e d) * Real.sq_sqrt he.le
  · rw [viaMiddle,max_eq_right (neg_nonpos.mpr hd)]
    norm_num
    ring

end Triple
end ReturnLaws
