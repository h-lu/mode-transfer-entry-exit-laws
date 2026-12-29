module

public import Statement
public import Proofs.WindowZero

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The spectral abscissa and imaginary part from the normalized potential -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

def mid (B : Op 2) := (mat B).trace/2
def rad (B : Op 2) := (mat B).trace^2/4 - (mat B).det

theorem square (B : Op 2) (z : ℂ) :
    (cp B).eval z = 0 ↔ (z - mid B)^2 = (rad B:ℂ) := by
  rw [cp,Matrix.charpoly_map,Matrix.charpoly_fin_two,← sub_eq_zero (a := (z - mid B)^2)]
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    show ∀ r, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl]
  unfold mid rad
  push_cast
  ring_nf

theorem leading_components (B : Op 2) (hz : (cp B).eval z = 0) (he : z.re = absc B) :
    z.re = mid B + Real.sqrt (max (rad B) 0) ∧
    |z.im| = Real.sqrt (max (-rad B) 0) := by
  have hu := (square B z).mp hz
  have hv : (cp B).eval (2 * mid B - z) = 0 := by
    rw [square,← hu]
    ring
  have hw := re_le_absc hv
  rw [← he] at hw
  simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hw
  have ha := congrArg Complex.re hu
  have hb := congrArg Complex.im hu
  simp only [sq,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    Complex.mul_re,Complex.mul_im] at ha hb
  have hd : (z.re - mid B)*z.im = 0 := by linarith
  rcases mul_eq_zero.mp hd with h|h
  · have hq : rad B = -z.im^2 := by rw [h] at ha; nlinarith
    rw [hq,max_eq_right (neg_nonpos.mpr (sq_nonneg _)),Real.sqrt_zero,neg_neg,
      max_eq_left (sq_nonneg _),Real.sqrt_sq_eq_abs,add_zero]
    exact ⟨sub_eq_zero.mp h,rfl⟩
  have hq : rad B = (z.re-mid B)^2 := by rw [h] at ha; nlinarith
  rw [hq,max_eq_left (sq_nonneg _),Real.sqrt_sq (by linarith : 0 ≤ z.re - mid B),
    max_eq_right (neg_nonpos.mpr (sq_nonneg _)),Real.sqrt_zero,h,abs_zero]
  exact ⟨by ring,rfl⟩

theorem middle_absc (B : Op 2) : absc B = mid B + Real.sqrt (max (rad B) 0) := by
  obtain ⟨z,hz,he⟩ := absc_attained (by decide) B
  exact he.symm.trans (leading_components B hz he).1

theorem pair_absc (hs : SplitPair A T) :
    absc A = absc (groupBlock 2 (T.inverse * A * T)) :=
  (hs.2.1.absc A).symm.trans (hs.2.2.2.absc_eq hs.1 (by decide) hs.2.2.1)

theorem on_pair (hs : SplitPair A T) (hz : (cp A).eval z = 0) (he : z.re = absc A) :
    (cp (groupBlock 2 (T.inverse * A * T))).eval z = 0 := by
  rw [← hs.2.1.similar A,cp_blocks hs.1 hs.2.2.1,eval_mul] at hz
  rcases mul_eq_zero.mp hz with h|h
  · exact h
  obtain ⟨w,hw,hu⟩ := absc_attained (by decide) (groupBlock 2 (T.inverse * A * T))
  exact ((hs.2.2.2 w hw z h).ne (he.trans ((pair_absc hs).trans hu.symm))).elim

theorem rad_eq (hs : SplitPair A T) :
    rad (groupBlock 2 (T.inverse * A * T)) = PairCuts.discriminant A / 4 := by
  rw [discriminant hs,rad]
  ring

theorem leading_im (hs : SplitPair A T) (hz : (cp A).eval z = 0) (he : z.re = absc A) :
    |z.im| = Real.sqrt (max (-(PairCuts.discriminant A / 4)) 0) := by
  rw [← rad_eq hs]
  exact (leading_components _ (on_pair hs hz he) (he.trans (pair_absc hs))).2

end Duo
end ReturnLaws
