module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Cyclic logarithmic increments and a telescoping transport identity -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

def xi (i : Fin k) : ℝ := ((i.val:ℝ) + 1/2)/k - 1/2

def res (g : Fin k → ℂ) := ∑ i, (g i)⁻¹

def mass (g : Fin k → ℂ) (i : Fin k) := (g i)⁻¹ / res g

def gap (d : Fin k → ℝ) (z : ℂ) (t : ℝ) (i : Fin k) : ℂ := z - ↑(t*d i)

theorem mass_sum (h : res g ≠ 0) : ∑ i, mass g i = 1 := by
  unfold mass
  rw [← Finset.sum_div]
  exact div_self h

theorem rotate_val (i : Fin k) :
    (finRotate k i).val = i.val + 1 ∨ (finRotate k i).val = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => rw [coe_finRotate]; split <;> simp

theorem cycle_sum (f : Fin k → ℂ) : ∑ i, (f (finRotate k i) - f i) = 0 := by
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate k) f,sub_self]

/-- The quadratic term also accounts for the derivative of the normalizing sum.
There is no division by the spatial variable, even at the central section. -/
theorem telescope (hlo : lo.val = 0) (hZ : Z lo = 0)
    (hD : ∀ i, Z (finRotate k i) - Z i = D i)
    (hH : ∀ i, z * D i = 1 - (k:ℂ)*H i) :
    ∑ i, ((xi i:ℂ)*D i + H i * D i / 2 + H i * Z i) = 0 := by
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f := fun (i : Fin k) => ((i.val:ℂ) - k/2) * Z i - z * Z i^2/2
  apply mul_left_cancel₀ hk
  rw [mul_zero,Finset.mul_sum,← cycle_sum f]
  apply Finset.sum_congr rfl
  intro i _
  have he : f (finRotate k i) = ((i.val:ℂ)+1-k/2)*Z (finRotate k i) -
      z * Z (finRotate k i)^2/2 := by
    rcases rotate_val i with h|h
    · simp only [f,h,Nat.cast_add,Nat.cast_one]
    · rw [show finRotate k i = lo from Fin.ext (h.trans hlo.symm)]
      simp [f,hZ]
  rw [he,show Z (finRotate k i) = D i + Z i from sub_eq_iff_eq_add.mp (hD i)]
  dsimp only [xi,f]
  push_cast
  have hc : (k:ℂ)*H i = 1 - z*D i := by linear_combination hH i
  field_simp
  linear_combination (2*Z i + D i) * hc

end Pole
end ReturnLaws
