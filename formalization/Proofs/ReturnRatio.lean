module

public import Statement
public import Proofs.ReturnRoot

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Relative errors in a finite signed product, including zero cuts -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

variable {A B E dErr : ℝ} {f g : Fin m → ℝ}

theorem ratio_pos (hA : A ≠ 0) (hd : dErr ≤ 1/2) (hB : |B-A| ≤ dErr*|A|) :
    0 < B/A ∧ |Real.log (B/A)| ≤ 2*dErr := by
  apply ScaleLimit.log_near hd
  rw [div_sub_one hA,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hA)).mpr hB

theorem ratio_cost (he : 0 < e) (ha : A ≠ 0)
    (hh : 0 < B/A ∧ |Real.log (B/A)| ≤ C) :
    B ≠ 0 ∧ sgn B = sgn A ∧ |costReal e B-costReal e A| ≤ e*C := by
  have hb : B ≠ 0 := by
    intro h
    exact hh.1.ne' (by rw [h,zero_div])
  refine ⟨hb,?_,?_⟩
  · exact (congrArg sgn (mul_div_cancel₀ B ha)).symm.trans (sgn_pos_factor hh.1)
  have ht := hh.2
  rw [Real.log_div hb ha] at ht
  unfold costReal
  rw [Real.log_abs,Real.log_abs,← mul_sub,abs_mul,abs_neg,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left ht he.le

theorem product_ratio (hf : (∏ j, f j) ≠ 0) (hd : dErr ≤ 1/2)
    (hg : ∀ j, |g j - f j| ≤ dErr*|f j|) :
    0 < (∏ j, g j) / (∏ j, f j) ∧
    |Real.log ((∏ j, g j) / (∏ j, f j))| ≤ m*(2*dErr) := by
  have hi (j) := ratio_pos (Finset.prod_ne_zero_iff.mp hf j (Finset.mem_univ _)) hd (hg j)
  rw [← Finset.prod_div_distrib]
  refine ⟨Finset.prod_pos fun j _ => (hi j).1,?_⟩
  rw [Real.log_prod (fun j _ => (hi j).1.ne')]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact (Finset.sum_le_sum (fun j _ => (hi j).2)).trans_eq (by simp)

def prefactor (P : Passage n d m) (δ E : ℝ) (f : Fin m → ℝ) :=
  E * Real.exp (∫ t in P.regularSet ∩ Icc P.a P.u, P.transport δ t) * (∏ j, f j)

theorem product_u (P : Passage n d m) (δ E : ℝ) (f : Fin m → ℝ) :
    P.product δ E f P.u = P.prefactor δ E f := by
  simp [product,carry,prefactor]

theorem prefactor_ratio (he : 0 < e) (hf : P.prefactor δ E f ≠ 0) (hd : dErr ≤ 1/2)
    (hg : ∀ j, |g j-f j| ≤ dErr*|f j|) :
    P.prefactor δ E g ≠ 0 ∧ sgn (P.prefactor δ E g) = sgn (P.prefactor δ E f) ∧
    |costReal e (P.prefactor δ E g)-costReal e (P.prefactor δ E f)| ≤ e*(m*(2*dErr)) := by
  apply ratio_cost he hf
  unfold prefactor at hf ⊢
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hf)]
  exact product_ratio (right_ne_zero_of_mul hf) hd hg

end Passage
end ReturnLaws
