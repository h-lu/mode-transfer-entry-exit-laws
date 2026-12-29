module

public import Statement
public import Proofs.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth transport for nonorthogonal projections by the commutator equation -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

variable {F J : ℝ → Op n}

def generator (J : ℝ → Op n) (t : ℝ) := deriv J t * J t - J t * deriv J t

theorem generator_cd (hj : ContDiffAt ℝ ∞ J t) : ContDiffAt ℝ ∞ (generator J) t := by
  have hd : ContDiffAt ℝ ∞ (deriv J) t := hj.derivWithin (by simp)
  exact (hd.mul hj).sub (hj.mul hd)

theorem commutator (hd : DifferentiableAt ℝ J t)
    (hp : ∀ᶠ x in 𝓝 t, J x * J x = J x) :
    deriv J t + J t * generator J t = generator J t * J t := by
  have he : J t * J t = J t := hp.self_of_nhds
  have hh : deriv J t * J t + J t * deriv J t = deriv J t :=
    (hd.hasDerivAt.mul hd.hasDerivAt).unique (hd.hasDerivAt.congr_of_eventuallyEq hp)
  have hz := congrArg (fun X => J t * X) hh
  simp only [mul_add,← mul_assoc,he,add_eq_right] at hz
  rw [generator,mul_sub,sub_mul,← mul_assoc _ (J t),← mul_assoc (J t),he,
    mul_assoc (deriv J t),he,hz,zero_sub,sub_zero,← sub_eq_add_neg,sub_eq_iff_eq_add]
  exact hh.symm

theorem transport (hc : ContinuousOn (generator J) (Icc a b))
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ J t ∧ ∀ᶠ x in 𝓝 t, J x * J x = J x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    J t * evol (generator J) 1 t s = evol (generator J) 1 t s * J s := by
  have hv := evolves_of_continuous hc 1
  let U := fun x => evol (generator J) 1 x s
  have hu (x) (hx : x ∈ Icc a b) :
      HasDerivWithinAt U (generator J x * U x) (Icc a b) x := by
    simpa only [div_one,one_smul] using hv.forward hx hs
  apply matrix_unique (e := 1) (Y := J * U) (W := fun x => U x * J s) hc hs _ _ _ ht
  · simp only [Pi.mul_apply,U,hv.self hs,mul_one,one_mul]
  · intro x hx
    have hh := (hd x hx).1.hasDerivAt.hasDerivWithinAt.mul (hu x hx)
    rw [← mul_assoc _ (generator J x),← add_mul,commutator (hd x hx).1 (hd x hx).2,
      mul_assoc] at hh
    simpa only [Pi.mul_apply,div_one,one_smul] using hh
  · intro x hx
    simpa only [div_one,one_smul,mul_assoc] using (hu x hx).mul_const (J s)

theorem evol_cd (hc : ContDiffOn ℝ ∞ F (Ioo a b))
    (hv : Evolves F e a b) (hs : s ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun t => evol F e t s) (Ioo a b) := by
  have hd (t) (ht : t ∈ Ioo a b) :=
    (hv.forward (Ioo_subset_Icc_self ht) hs).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => simpa using (hv.cont hs).mono Ioo_subset_Icc_self
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact ((contDiffOn_const (c := 1/e)).smul ((hc.of_le (by simp)).mul ih)).congr
      fun x hx => (hd x hx).deriv

end Duo
end ReturnLaws
