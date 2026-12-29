module

public import Statement
public import Proofs.GradeLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A bounded array for all rescaled spatial coefficients -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

abbrev Coeff (g k : ℕ) := Fin g → Fin g → Fin k → ℝ

def coeffs (G : Graded n g q) (k : ℕ) (S : Scale q) (e' : ℝ) : Coeff g k :=
  fun i j l => if l.val < G.count i j then
    G.perturb (gradeOrder k) S.ξ e' i j l / S.α^(G.count i j-l.val) else 0

def partialChange (G : Graded n g q) (X Y : Coeff g k) : Coeff g k :=
  fun i j l => if 3 ≤ G.count i j - l.val then Y i j l else X i j l

def retained (G : Graded n g q) (k : ℕ) (S : Scale q) :=
  G.partialChange (G.coeffs k S 0) (G.coeffs k S S.e)

def attenuate (G : Graded n g q) (z : ℝ) (X : Coeff g k) : Coeff g k :=
  fun i j l => if l.val < G.count i j then z^(G.count i j-l.val) * X i j l else 0

def supported (G : Graded n g q) (X : Coeff g k) :=
  ∀ i j l, G.count i j ≤ (l : Fin k).val → X i j l = 0

variable {X Y : Coeff g k}

theorem coeff_le (X : Coeff g k) (i j : Fin g) (l : Fin k) :
    |X i j l| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ l).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))

theorem coeff_norm (hC : 0 ≤ C) (h : ∀ i j l, |X i j l| ≤ C) : ‖X‖ ≤ C := by
  simp only [pi_norm_le_iff_of_nonneg hC,Real.norm_eq_abs]
  exact h

theorem coeffs_supported (G : Graded n g q) (k : ℕ) (S : Scale q) (e' : ℝ) :
    G.supported (G.coeffs k S e') := fun _ _ _ h => ite_eq_right (not_lt.mpr h)

theorem retained_supported (G : Graded n g q) (k : ℕ) (S : Scale q) :
    G.supported (G.retained k S) := by
  intro i j l h
  simp [retained,partialChange,G.coeffs_supported k S _ i j l h]

theorem attenuate_one (h : G.supported X) : G.attenuate 1 X = X := by
  funext i j l
  by_cases hi : l.val < G.count i j
  · simp [attenuate,hi]
  simp [attenuate,hi,h _ _ _ (le_of_not_gt hi)]

theorem partial_norm (hX : ‖X‖ ≤ C) (hY : ‖Y‖ ≤ C) (G : Graded n g q) :
    ‖G.partialChange X Y‖ ≤ C := by
  apply coeff_norm ((norm_nonneg _).trans hX)
  intro i j l
  unfold partialChange
  split
  · exact (coeff_le _ _ _ _).trans hY
  exact (coeff_le _ _ _ _).trans hX


theorem Short.coeff_bound (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hS : G.ScaleOK k ζ L S) (he : e ∈ ({0,S.e} : Set ℝ)) :
    ‖G.coeffs k S e‖ ≤ L^k := by
  have hL := hr.mult
  apply coeff_norm (by positivity)
  intro i j l
  unfold coeffs
  split
  · rename_i hl
    exact (hS.scaled_coefficient i j hl he).trans
      (pow_le_pow_right₀ hr.large ((Nat.sub_le _ _).trans (hs.count_le i j)))
  rw [abs_zero]
  positivity

theorem attenuate_norm (G : Graded n g q) (hz : z ∈ Icc (0:ℝ) 1) (X : Coeff g k) :
    ‖G.attenuate z X‖ ≤ z * ‖X‖ := by
  apply coeff_norm (mul_nonneg hz.1 (norm_nonneg _))
  intro i j l
  unfold attenuate
  split
  · rename_i hl
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz.1 _)]
    exact mul_le_mul (by simpa using pow_le_pow_of_le_one hz.1 hz.2 (Nat.sub_pos_of_lt hl))
      (coeff_le _ _ _ _) (abs_nonneg _) hz.1
  rw [abs_zero]
  exact mul_nonneg hz.1 (norm_nonneg _)

theorem partial_decay (G : Graded n g q) (hz : z ∈ Icc (0:ℝ) 1) (X Y : Coeff g k) :
    ‖G.attenuate z (G.partialChange X Y) - G.attenuate z X‖ ≤ z^3 * (‖Y‖+‖X‖) := by
  have hz' := hz.1
  apply coeff_norm (by positivity)
  intro i j l
  simp only [Pi.sub_apply,attenuate,partialChange]
  by_cases hl : 3 ≤ G.count i j-l.val
  · have hh : l.val < G.count i j := by omega
    rw [ite_eq_left hh,ite_eq_left hh,ite_eq_left hl,← mul_sub,abs_mul,
      abs_of_nonneg (pow_nonneg hz.1 _)]
    exact mul_le_mul (pow_le_pow_of_le_one hz.1 hz.2 hl)
      ((abs_sub _ _).trans (add_le_add (coeff_le _ _ _ _) (coeff_le _ _ _ _)))
      (abs_nonneg _) (by positivity)
  rw [ite_eq_right hl,sub_self,abs_zero]
  positivity

theorem attenuate_smooth (G : Graded n g q) (X : Coeff g k) :
    ContDiff ℝ ∞ (fun z => G.attenuate z X) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro l
  unfold attenuate
  split_ifs <;> fun_prop

end Graded
end ReturnLaws
