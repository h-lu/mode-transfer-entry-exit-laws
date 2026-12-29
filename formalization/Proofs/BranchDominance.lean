module

public import Statement
public import Proofs.BranchContraction
public import Proofs.BranchCurvature

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The larger real solution cannot be overtaken by another root -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

namespace Valley
variable (hv : Valley d i c)
include hv

theorem budget (hx : c ≤ x) (hx' : x < d i) :
    (∑ j ∈ Finset.univ.erase i, (x-d j)⁻¹) ≤ (d i-x)⁻¹ := by
  have he := hv.zero
  rw [balance,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← neg_sub (d i) c,inv_neg,neg_add_eq_zero] at he
  apply le_trans _ ((inv_le_inv₀ (sub_pos.mpr hv.upper) (sub_pos.mpr hx')).mpr
    (sub_le_sub_left hx _))
  rw [he]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := hv.lower j (Finset.mem_erase.mp hj).1
  exact (inv_le_inv₀ (sub_pos.mpr (hj'.trans_le hx)) (sub_pos.mpr hj')).mpr
    (sub_le_sub_right hx _)

theorem dominates (hk : 2 ≤ k) (hx : c ≤ x) (hx' : x < d i) :
    Top d (product d x) x := by
  refine ⟨rfl,fun w hw => ?_⟩
  by_contra! h
  change x < w.re at h
  have hn : w ≠ x := by intro he; rw [he,Complex.ofReal_re] at h; exact lt_irrefl _ h
  have hl (j) (hj : j ≠ i) := (hv.lower j hj).trans_le hx
  have hs : product d w ≠ 0 := hw.trans_ne
    ((real_value d x).trans_ne (Complex.ofReal_ne_zero.mpr (gap_neg hx' hl).ne))
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin k)))
    (by rw [Finset.card_univ,Fintype.card_fin]; omega) i
  let S := Finset.univ.erase i
  let B := ∏ j ∈ S, ((x:ℂ)-d j)/(w-d j)
  have hu : ‖B-1‖ < ‖w-(x:ℂ)‖ * (d i-x)⁻¹ :=
    (ratio_lt h.le hn hl ⟨j,hj⟩).trans_le
      (mul_le_mul_of_nonneg_left (hv.budget hx hx') (norm_nonneg _))
  have he : (w-d i) = ((x:ℂ)-d i)*B := by
    unfold B S
    rw [Finset.prod_div_distrib,← mul_div_assoc,eq_div_iff
      (Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne hs j),
      Finset.mul_prod_erase _ (fun j => w - d j) (Finset.mem_univ i),Finset.mul_prod_erase _ (fun j => (x:ℂ) - d j) (Finset.mem_univ i)]
    exact hw
  have ha : w-(x:ℂ) = ((x:ℂ)-d i)*(B-1) := by
    rw [mul_sub,← he,mul_one]
    abel
  have hv' := congrArg norm ha
  rw [norm_mul,norm_sub_rev (x:ℂ),← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hx'.le)] at hv'
  rw [← div_eq_mul_inv,lt_div_iff₀ (sub_pos.mpr hx'),mul_comm] at hu
  exact hu.ne hv'.symm

theorem winner (hk : 2 ≤ k) (hx : c ≤ x) (hx' : x < d i) (he : value d x = a) :
    selected d a = x := by
  refine Upper.unique (selection (by omega) d a) ?_ (by omega) ?_
  · have ht := hv.dominates hk hx hx'
    rw [real_value,he] at ht
    exact ⟨ht,fun _ => le_rfl⟩
  · apply Complex.ofReal_ne_zero.mpr
    rw [← he]
    exact (gap_neg hx' (fun j hj => (hv.lower j hj).trans_le hx)).ne

end Valley

end Branch
end ReturnLaws
