module

public import Statement
public import Proofs.PoleCycle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Centered exponents and cancellation of the common section scale -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

variable {s : ℝ}

def power (s : ℝ) (i : Fin k) := xi i - s / (2 * (k:ℝ))

theorem xi_rev (i : Fin k) : xi (Fin.revPerm i) = -xi i := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have he : (i.rev.val:ℝ) + i.val + 1 = k := by
    exact_mod_cast (show i.rev.val + i.val + 1 = k by simp only [Fin.val_rev]; omega)
  rw [Fin.revPerm_apply]
  unfold xi
  field_simp
  linear_combination 2 * he

theorem xi_sum (k : ℕ) : (∑ i : Fin k, xi i) = 0 := by
  have he := Equiv.sum_comp (@Fin.revPerm k) xi
  simp only [xi_rev,Finset.sum_neg_distrib] at he
  linarith

theorem left_power (hl : lo.val = 0) : power 1 lo = -(1:ℝ)/2 := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [power,xi,hl,Nat.cast_zero]
  field_simp; ring

theorem right_power (hh : hi.val + 1 = k) : power (-1) hi = -(-1:ℝ)/2 := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (hi.val:ℝ) + 1 = k := by exact_mod_cast hh
  unfold power xi
  field_simp
  linear_combination 2 * he

theorem power_sum (hi : power s i = -s/2) :
    ∑ j ∈ Finset.univ.erase i, power s j = 0 := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),hi]
  simp only [power,Finset.sum_sub_distrib,xi_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem separate_scale (hi : power s i = -s/2) {H L : Fin k → ℝ}
    (he : ∀ j, j ≠ i → H j = x + L j) :
    (∑ j, xi j * H j) + s/2 * H i =
      s/(2*(k:ℝ)) * (∑ j, H j) + ∑ j ∈ Finset.univ.erase i, power s j * L j := by
  have ha : (∑ j, xi j * H j) =
      (∑ j, power s j * H j) + s/(2*(k:ℝ)) * (∑ j, H j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold power
    ring
  have hb : (∑ j ∈ Finset.univ.erase i, power s j * H j) =
      ∑ j ∈ Finset.univ.erase i, power s j * L j := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i, power s j * (x + L j) :=
        Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_erase.mp hj).1]
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,power_sum hi,
        zero_mul,zero_add]
  rw [ha,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,hb]
  ring

end Pole
end ReturnLaws
