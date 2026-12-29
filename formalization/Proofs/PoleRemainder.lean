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

/-! ## Second-order expansion of the cyclic product at a merging pair -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

def quadratic (s : Finset (Fin k)) (f : Fin k → ℂ) : ℂ :=
  (∑ i ∈ s, f i)^2 - ∑ i ∈ s, (f i)^2

theorem product_expansion (s : Finset (Fin k)) :
    ∃ R : ℂ × (Fin k → ℂ) → ℂ, Continuous R ∧ ∀ (z : ℂ) (f : Fin k → ℂ),
    (∏ i ∈ s, (1-2*z*f i)) = 1 - 2*z*(∑ i ∈ s, f i) +
      2*z^2*quadratic s f + 2*z^3*R (z,f) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,continuous_const,fun z f => by simp [quadratic]⟩
  | @insert i s hi ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨fun p => (1-2*p.1*p.2 i)*R p - 2*p.2 i * quadratic s p.2,?_,?_⟩
    · unfold quadratic
      fun_prop
    intro z f
    rw [Finset.prod_insert hi,he]
    simp only [quadratic,Finset.sum_insert hi]
    ring

theorem regularizer (k : ℕ) :
    ∃ P : ℂ × (Fin k → ℂ) → ℂ, Continuous P ∧
      (∀ f, (∑ i, f i) = 0 → P (0,f) = ∑ i, (f i)^2) ∧
      ∀ (z : ℂ) (g : Fin k → ℂ), (∀ i, g i ≠ 0) → z ≠ 0 →
        (∏ i, (g i-2*z)) = ∏ i, g i →
        P (z,fun i => (g i)⁻¹) = -res g / z := by
  obtain ⟨R,hR,h⟩ := product_expansion (Finset.univ : Finset (Fin k))
  refine ⟨fun p => -quadratic Finset.univ p.2 - p.1 * R p,?_,?_,?_⟩
  · unfold quadratic
    fun_prop
  · intro f hf
    simp [quadratic,hf]
  intro z g hg hz he
  have hp : (∏ i, (1-2*z*(g i)⁻¹)) = 1 := by
    calc
      _ = ∏ i, (g i-2*z)/g i := Finset.prod_congr rfl fun i _ => by
        field_simp [hg i]
      _ = _ := by rw [Finset.prod_div_distrib,he,div_self (Finset.prod_ne_zero_iff.mpr
          fun i _ => hg i)]
  rw [h] at hp
  apply (eq_div_iff hz).mpr
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hz)
  unfold res
  linear_combination -hp

end Pole
end ReturnLaws
