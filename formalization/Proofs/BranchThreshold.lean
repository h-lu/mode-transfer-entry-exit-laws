module

public import Statement
public import Proofs.BranchCases
public import Proofs.BranchHalf

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A single collision radius on each open half-line -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

structure Crossing (d : Fin k → ℝ) (a r : ℝ) : Prop where
  pos : 0 < r
  inside : ∀ t, 0 < t → t < r → 0 < (selected (line d t) a).im
  hit : (selected (line d r) a).im = 0 ∧
    (equation (line d r) a).rootMultiplicity (selected (line d r) a) = 2
  outside : ∀ t, r < t → (selected (line d t) a).im = 0 ∧
    (equation (line d t) a).rootMultiplicity (selected (line d t) a) = 1

theorem value_scale (d : Fin k → ℝ) (t x : ℝ) :
    value (line d t) (t*x) = t^k*value d x := by
  simp only [value,line,← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

theorem crossing (hk : 2 ≤ k) (ha : a < 0) (hd : ∀ j, j ≠ i → d j < d i) :
    ∃ r, Crossing d a r := by
  obtain ⟨c,hc⟩ := exists_valley hk hd
  have hn := hc.neg
  have hp : 0 < a/value d c := div_pos_of_neg_of_neg ha hn
  let r := (a/value d c)^((k:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have he : a = r^k*value d c := by
    unfold r
    rw [Real.rpow_inv_natCast_pow hp.le (by omega),div_mul_cancel₀ _ hn.ne]
  have hv (t) (ht : 0 < t) : Valley (line d t) i (t*c) := hc.scale ht
  refine ⟨r,hr,fun t ht hl => (hv t ht).pair hk ?_,?_,fun t ht =>
    (hv t (hr.trans ht)).exterior hk ?_ ha⟩
  · rw [value_scale,he]
    exact mul_lt_mul_of_neg_right (pow_lt_pow_left₀ hl ht.le (by omega)) hn
  · have hh := (hv r hr).turn hk (a := a) (by rw [value_scale,← he])
    exact ⟨by rw [hh.1,Complex.ofReal_im],hh.2⟩
  · rw [value_scale,he]
    exact mul_lt_mul_of_neg_right (pow_lt_pow_left₀ ht hr.le (by omega)) hn

end Branch
end ReturnLaws
