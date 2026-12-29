module

public import Statement
public import Proofs.BranchRoots

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The signed corner contribution to a bidiagonal determinant -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def band (d : Fin k → ℝ) (z : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => (if i = j then z - d i else 0) -
    (if i.val+1 = j.val then 1 else 0)

theorem band_det (d : Fin k → ℝ) (z : ℂ) : (band d z).det = product d z := by
  have ha : (band d z).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [band,h.ne',show i.val+1 ≠ j.val by omega]
  rw [Matrix.det_of_isUpperTriangular ha]
  simp [band,product]

theorem minor_det (d : Fin (k+1) → ℝ) (z : ℂ) :
    ((band d z).submatrix Fin.castSucc Fin.succ).det = (-1)^k := by
  have ha : ((band d z).submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have he : i.castSucc ≠ j.succ := by intro hh; apply_fun Fin.val at hh; simp at hh; omega
    simp [band,he,show i.val ≠ j.val by omega]
  rw [Matrix.det_of_isLowerTriangular _ ha]
  have he (i : Fin k) : i.castSucc ≠ i.succ := by
    intro hh; apply_fun Fin.val at hh; simp at hh
  simp [band,he]

theorem corner_det (hk : 0 < k) (d : Fin k → ℝ) (z g : ℂ)
    (lo hi : Fin k) (hl : lo.val = 0) (hu : hi.val+1 = k)
    (M : Matrix (Fin k) (Fin k) ℂ)
    (he : ∀ i j, M i j = band d z i j - if i=hi ∧ j=lo then g else 0) :
    M.det = product d z - g := by
  cases k with
  | zero => omega
  | succ n =>
    have hl' : lo = 0 := Fin.ext hl
    have hu' : hi = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    subst lo hi
    have hb (i : Fin (n+1)) : M.submatrix i.succAbove Fin.succ =
        (band d z).submatrix i.succAbove Fin.succ := by
      ext1 j k
      simp [he]
    rw [← band_det,show (band d z).det - g = -g + (band d z).det by ring,← sub_eq_iff_eq_add]
    rw [Matrix.det_succ_column_zero,Matrix.det_succ_column_zero,← Finset.sum_sub_distrib]
    simp_rw [hb]
    rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
    · rw [Fin.succAbove_last,minor_det,Fin.val_last,he]
      simp only [and_self,ite_true]
      have ht : ((-1:ℂ)^n)^2 = 1 := by rw [← pow_mul,mul_comm n,pow_mul]; norm_num
      linear_combination -g * ht
    · intro i _ hi
      simp [he,hi]

end Branch
end ReturnLaws
