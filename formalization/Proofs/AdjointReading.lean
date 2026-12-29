module

public import Statement
public import Proofs.AdjointValue
public import Proofs.EntryWeighted

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Unweighting the auxiliary test at a fixed early section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
open Adjoint
variable {T : DualSeries n} {j k : ℕ} {B : ℝ → ℝ → Op n}
namespace RowBounds
variable (h : P.RowBounds X δ l T j e C)
include h in
theorem unweight (hl : 0 < l) (hc : ContinuousOn P.lam (P.early l))
    (hy : (P.layer X δ e).2 (l/e) = Y (P.a+l)) :
    poly T.row (j+2) (P.a+l) e (weighted e P.S Y (P.a+l)) =
      Real.exp (tilt T j P.a e (P.a+l)) * test P X δ T j e (l/e) := by
  have he := h.small.1
  rw [test,h.weight hc (right_mem_Icc.mpr (div_pos hl he).le),
    mul_div_cancel₀ _ he.ne',hy,← mul_assoc,← mul_assoc,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,one_mul,weighted,map_smul,smul_eq_mul]

def price (P : Passage n d m) (X : ℝ → ℝ) (δ l : ℝ) (j : ℕ) (C L : ℝ) :=
  Real.exp (C*l) * L + P.scalar δ (P.a+l) P.a * (2*C*l) * |P.E X δ j|

theorem price_pos (P : Passage n d m) (X : ℝ → ℝ) (δ : ℝ) (hl : 0 < l) (j : ℕ)
    (hC : 0 < C) (hL : 0 < L) : 0 < price P X δ l j C L := by
  have := P.scalar_pos δ (P.a+l) P.a
  unfold price
  positivity

include h in
theorem reading (hl : 0 < l) (hc : ContinuousOn P.lam (P.early l))
    (hd : ContinuousOn (P.transport δ) (P.early l)) (he : C*l*e ≤ 1)
    (hy : (P.layer X δ e).2 (l/e) = Y (P.a+l))
    (ht : |test P X δ T j e (l/e) - P.incidentAt X δ j e| ≤ L * e^(j+1)) :
    |poly T.row (j+2) (P.a+l) e (weighted e P.S Y (P.a+l)) -
      P.incidentAt X δ j e * P.scalar δ (P.a+l) P.a| ≤ price P X δ l j C L * e^(j+1) := by
  let a := tilt T j P.a e (P.a+l)
  have ha : Real.exp a ≤ Real.exp (C*l) := Real.exp_le_exp.mpr
    ((le_abs_self _).trans (h.tilt_bound (right_mem_Icc.mpr (le_add_of_nonneg_right hl.le))))
  rw [h.unweight hl hc hy,price,add_mul]
  apply (abs_sub_le _ (Real.exp a * P.incidentAt X δ j e) _).trans
  refine add_le_add ?_ ?_
  · rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
    exact mul_le_mul ha ht (abs_nonneg _) (Real.exp_pos _).le
  rw [mul_comm (P.incidentAt X δ j e),← sub_mul,abs_mul,incidentAt,abs_mul,
    abs_of_pos (pow_pos h.small.1 _)]
  apply (mul_le_mul_of_nonneg_right (h.exponential hl hd he)
    (mul_nonneg (pow_pos h.small.1 j).le (abs_nonneg (P.E X δ j)))).trans_eq
  ring

end RowBounds
end Passage
end ReturnLaws
