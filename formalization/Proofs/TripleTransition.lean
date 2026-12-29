module

public import Statement
public import Proofs.TripleCoarse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Location of the comparison window -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian

theorem sqrt_tends : Tendsto (fun e : ℝ => Real.sqrt e) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa only [← root_scale] using length_small 1,
    Eventually.mono self_mem_nhdsWithin (fun _ he => Real.sqrt_pos.mpr he)⟩

theorem fixed_middle (hd : 0 < d) :
    Tendsto (fun e => cdf (Real.sqrt 2*z e d)) (𝓝[>] 0) (𝓝 1) := by
  apply cdf_lim.comp
  simp only [z,div_eq_mul_inv]
  exact Tendsto.const_mul_atTop (by positivity) (Tendsto.const_mul_atTop hd
    sqrt_tends.inv_tendsto_nhdsGT_zero)

theorem comparable_mul (he : 0 < e) {C a b : ℝ} :
    Comparable C (e*a) (e*b) ↔ Comparable C a b := by
  rw [Comparable,Comparable,mul_left_comm C e,mul_left_comm C e,
    mul_pos_iff_of_pos_left he,mul_le_mul_iff_right₀ he,mul_le_mul_iff_right₀ he]

theorem compare_iff (B : Op 3) (he : 0 < e) (hd : 0 ≤ d) (C : ℝ) :
    Comparable C |directTerm B e d| |viaMiddle B e d| ↔
    Comparable C (|Real.sqrt Real.pi * mat B 2 0| * Real.exp (-q e d))
      (|2*Real.pi*P B| * cdf (Real.sqrt 2*z e d)) := by
  have hp := (cdf_range (show 0 ≤ Real.sqrt 2*z e d by unfold z; positivity)).1
  rw [(pos_terms B he hd).1,(pos_terms B he hd).2,abs_mul,abs_mul e,abs_of_pos he,
    abs_mul,abs_mul (2*Real.pi*P B),abs_of_pos (Real.exp_pos _),
    abs_of_pos (by linarith : 0 < cdf (Real.sqrt 2*z e d)),comparable_mul he]

variable {A U C L : ℝ}

theorem cost_bounded (ha : 0 < A) (hu : 0 < U) (hc : 0 < C)
    (ht : t ∈ Icc (1/2 : ℝ) 1)
    (h : Comparable C (A * Real.exp (-x)) (U * t)) :
    |x| ≤ 2*C*A/U + C*U/A := by
  have h₁ : Real.exp x ≤ 2*C*A/U := by
    have h₂ := mul_le_mul_of_nonneg_right h.2.1 (Real.exp_pos x).le
    rw [mul_assoc C,mul_assoc A,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at h₂
    rw [le_div_iff₀ hu]
    linarith only [h₂,mul_le_mul_of_nonneg_right ht.1 (mul_pos hu (Real.exp_pos x)).le]
  have h₂ : Real.exp (-x) ≤ C*U/A := by
    rw [le_div_iff₀ ha,mul_comm]
    exact h.2.2.trans (by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) ht.2)
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-x),Real.exp_pos x],
    by linarith [Real.add_one_le_exp x,Real.exp_pos (-x)]⟩


theorem cost_comparable (ha : 0 < A) (hu : 0 < U) (ht : t ∈ Icc (1/2 : ℝ) 1)
    (hx : |x| ≤ L) :
    Comparable (max (U*Real.exp L/A) (2*A*Real.exp L/U))
      (A * Real.exp (-x)) (U * t) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hp : 0 < t := by linarith [ht.1]
  refine ⟨by positivity,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc
      _ ≤ U := mul_le_of_le_one_right hu.le ht.2
      _ = U*Real.exp x/A * (A * Real.exp (-x)) := by
        rw [Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc
      _ ≤ A * Real.exp L := by gcongr; linarith
      _ = 2*A*Real.exp L/U * (U * (1/2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht.1 hu.le) (by positivity)

theorem transition (B : Op 3) : Transition B := by
  refine ⟨cdf_zero,fun _ hd => fixed_middle hd,?_⟩
  intro hb hp d hd
  let A := |Real.sqrt Real.pi * mat B 2 0|
  let U := |2*Real.pi*P B|
  have ha : 0 < A := abs_pos.mpr (mul_ne_zero (by positivity) hb)
  have hu : 0 < U := abs_pos.mpr (mul_ne_zero (by positivity) hp)
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨2*C*A/U+C*U/A,by positivity,?_⟩
    filter_upwards [root_regime,h,hd] with e r hh he
    exact cost_bounded ha hu hc
      (cdf_range (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg he.1.le r.root.le)))
      ((compare_iff B r.pos he.1.le C).mp hh)
  · rintro ⟨L,_,h⟩
    refine ⟨max (U*Real.exp L/A) (2*A*Real.exp L/U),by positivity,?_⟩
    filter_upwards [root_regime,h,hd] with e r hh he
    exact (compare_iff B r.pos he.1.le _).mpr
      (cost_comparable ha hu
        (cdf_range (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg he.1.le r.root.le))) hh)

end Triple
end ReturnLaws
