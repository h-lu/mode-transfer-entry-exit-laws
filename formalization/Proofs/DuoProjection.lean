module

public import Statement
public import Proofs.DuoUnique

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Frame-independent trace, determinant and projection -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

def picked (A : Op n) := Classical.epsilon (SplitPair A)

theorem chosen (h : SplitPair A T) : SplitPair A (picked A) :=
  Classical.epsilon_spec (p := SplitPair A) ⟨T,h⟩

theorem relative (ht : InversePair T T.inverse) (hu : InversePair U U.inverse) (A : Op n) :
    (T.inverse * A * T) * (T.inverse * U) = (T.inverse * U) * (U.inverse * A * U) := by
  rw [← mul_assoc, mul_assoc _ T,ht.1,mul_one, mul_assoc T.inverse U,
    ← mul_assoc U,← mul_assoc U,hu.1,one_mul,mul_assoc]

theorem coordinates (ht : SplitPair A T) (hu : SplitPair A U) :
    blockPart 2 (T.inverse * U) = T.inverse * U := by
  obtain ⟨hn,hi,hb,hs⟩ := ht
  obtain ⟨_,hj,hc,hl⟩ := hu
  exact intertwiner hn hb hs hc hl ((hi.similar A).trans (hj.similar A).symm) (relative hi hj A)

theorem projection (ht : SplitPair A T) : pairProj A = T * headProj n 2 * T.inverse := by
  have hu := chosen ht
  have hc := block_comm (coordinates ht hu)
  have he := congrArg (fun V => T * V * (picked A).inverse) hc
  simp only [← mul_assoc, ht.2.1.1, one_mul] at he
  rw [mul_assoc _ (picked A),hu.2.1.1,mul_one] at he
  exact he.symm

theorem proj_mul (ht : SplitPair A T) : pairProj A * T = T * headProj n 2 := by
  rw [projection ht,mul_assoc,ht.2.1.2,mul_one]

theorem proj_sq (ht : SplitPair A T) : pairProj A * pairProj A = pairProj A := by
  conv_lhs => rhs; rw [projection ht]
  rw [← mul_assoc,← mul_assoc,proj_mul ht,mul_assoc T,head_sq,projection ht]

theorem trace_det (ht : SplitPair A T) (hu : SplitPair A U) :
    let B := mat (groupBlock 2 (T.inverse * A * T))
    let H := mat (groupBlock 2 (U.inverse * A * U))
    B.trace = H.trace ∧ B.det = H.det := by
  have he := same_head hu.1 hu.2.2.1 hu.2.2.2 ht.2.2.1 ht.2.2.2
    ((hu.2.1.similar A).trans (ht.2.1.similar A).symm)
  dsimp only
  rw [Matrix.charpoly_fin_two,Matrix.charpoly_fin_two] at he
  have h₀ := congrArg (eval (0 : ℝ)) he
  have h₁ := congrArg (eval (1 : ℝ)) he
  simp at h₀ h₁
  exact ⟨by linarith,h₀⟩

theorem discriminant (ht : SplitPair A T) :
    PairCuts.discriminant A =
      (mat (groupBlock 2 (T.inverse * A * T))).trace^2 -
        4 * (mat (groupBlock 2 (T.inverse * A * T))).det := by
  obtain ⟨h,d⟩ := trace_det ht (chosen ht)
  rw [h,d]
  rfl

end Duo
end ReturnLaws
