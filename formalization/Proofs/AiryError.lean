module

public import Statement
public import Proofs.AiryEnds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A joint scaled error estimate with signed endpoint coefficients -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

def expense (n : ℕ) := max 1 (max (recessCost n) (max (growCost n) (oscCost n)))
theorem expense_pos (n : ℕ) : 0 < expense n := lt_max_of_lt_left one_pos

theorem signed_four (z : ℝ) : z = fourth z^4 ∨ z = -(fourth z^4) := by
  rw [fourth_pow]
  rcases le_total 0 z with hp|hp
  · exact Or.inl (abs_of_nonneg hp).symm
  exact Or.inr (by rw [abs_of_nonpos hp,neg_neg])

theorem rescale_error {A U L D : ℝ} (ha : 0 < A) (hh : 0 < h) (hr : 0 < r)
    (he : |U-L| ≤ D/(r/h)^6) (hd : D ≤ C) :
    |A*U-A*L| ≤ A * (C * (h/r)^6) := by
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply he.trans
  rw [div_eq_mul_inv,← inv_pow,inv_div]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem scaled_error (hn : n ≤ 1) (hh : 0 < h) (hz : x ≠ 0) :
    let r := fourth x
    |colA n h x - amp n r * leadA n x (r/h)| ≤ amp n r * (expense n * (h/r)^6) ∧
    |colB n h x - amp n r * leadB n x (r/h)| ≤ amp n r * (expense n * (h/r)^6) := by
  have hr := fourth_pos hz
  have ha := amp_pos n hr
  have ht := div_pos hr hh
  dsimp only
  rcases lt_or_gt_of_ne hz with hl|hl
  · have hq : -fourth x^4 = x := by rw [fourth_pow,abs_of_neg hl,neg_neg]
    have hv := negative_scale hn hh hr
    rw [hq] at hv
    rw [hv.1,hv.2,leadA,leadB,ite_eq_right hl.not_ge,ite_eq_right hl.not_ge]
    have hp : oscCost n ≤ expense n := le_max_of_le_right
      (le_max_of_le_right (le_max_right ..))
    exact ⟨rescale_error ha hh hr (osc_parts n ht).1 hp,
      rescale_error ha hh hr (osc_parts n ht).2 hp⟩
  have hv := positive_scale hn hh hr
  rw [fourth_pow,abs_of_pos hl] at hv
  rw [hv.1,hv.2,leadA,leadB,ite_eq_left hl.le,ite_eq_left hl.le]
  exact ⟨rescale_error ha hh hr (recess_close n ht) (le_max_of_le_right (le_max_left ..)),
    rescale_error ha hh hr (grow_close n ht)
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))⟩

theorem far_size {y v : ℝ} (hh : 0 < h) (hr : h ≤ r)
    (hp : |y - amp n r * v| ≤ amp n r * (expense n * (h/r)^6)) (hv : |v| ≤ 1) :
    |y| ≤ amp n r * (1+expense n) := by
  have hu := hh.trans_le hr
  have ha := amp_pos n hu
  have hb := abs_sub_le y (amp n r*v) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos ha] at hb
  apply hb.trans
  have ht := pow_le_one₀ (div_nonneg hh.le hu.le) ((div_le_one hu).mpr hr) (n := 6)
  have hx := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (expense_pos n).le ht) ha.le
  linarith only [hp,hx,mul_le_of_le_one_right ha.le hv]

end Airy
end ReturnLaws
