module

public import Statement
public import Proofs.PoleWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Reindexing the adjacent-pair product in the frozen definition of the amplitude -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

theorem adjacent_before (hlo : lo.val = 0) (f : Fin k → ℝ) :
    (∑ j : Fin k, ∑ i : Fin k, if i.val + 1 = j.val then f j else 0) =
      ∑ j ∈ Finset.univ.erase lo, f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lo)]
  have h : (∑ i : Fin k, if i.val + 1 = lo.val then f lo else 0) = 0 := by simp [hlo]
  rw [h,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j.val ≠ lo.val := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
  let i : Fin k := ⟨j.val-1,by omega⟩
  have hi : i.val+1 = j.val := by dsimp [i]; omega
  have he (u : Fin k) : u.val+1 = j.val ↔ u = i := by rw [← hi,Nat.add_right_cancel_iff,Fin.val_inj]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem adjacent_after (hhi : hi.val+1 = k) (g : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, if i.val + 1 = j.val then g i else 0) =
      ∑ i ∈ Finset.univ.erase hi, g i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hi)]
  have hh (j : Fin k) : hi.val + 1 ≠ j.val := by omega
  simp only [hh,ite_false,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i hi'
  have hn : i.val ≠ hi.val := fun he => (Finset.mem_erase.mp hi').1 (Fin.ext he)
  let j : Fin k := ⟨i.val+1,by omega⟩
  have he (u : Fin k) : i.val+1 = u.val ↔ j = u := by
    change j.val = u.val ↔ j = u
    exact Fin.val_inj
  simp only [he,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem adjacent_sum (hl : lo.val = 0) (hh : hi.val+1 = k) (g f : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, if i.val + 1 = j.val then g i - f j else 0) =
      (∑ i ∈ Finset.univ.erase hi, g i) - ∑ j ∈ Finset.univ.erase lo, f j := by
  rw [← adjacent_after hh,← adjacent_before hl]
  rw [Finset.sum_comm (f := fun (j i : Fin k) => if i.val+1 = j.val then f j else 0)]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem adjacent_exponents (he : i.val+1 = j.val) :
    (j.val:ℝ)/(k:ℝ) - 1/2 = power (-1) i ∧ (j.val:ℝ)/(k:ℝ) - 1/2 = power 1 j := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [power,power,xi,xi,← he,Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp <;> ring

end Pole
end ReturnLaws
