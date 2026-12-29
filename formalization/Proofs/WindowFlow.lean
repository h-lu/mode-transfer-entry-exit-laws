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

/-! ## Changes of state and of scalar rate for the exact normalized evolution -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {g S : ℝ → Op n} {μ ν γ : ℝ → ℝ}

theorem change_rule (he : 0 < η) (h : η • T + U * A = B * U + α • U) (V : Op n) (β : ℝ) :
    T * V + U * ((1/η) • ((A - β • 1) * V)) =
      (1/η) • ((B - (β-α) • 1) * (U * V)) := by
  have hh := congrArg (fun X => X * V) h
  simp only [add_mul,op_smul_mul,mul_assoc] at hh
  rw [op_mul_smul,sub_mul,op_smul_mul,one_mul,mul_sub,op_mul_smul,sub_mul,
    op_smul_mul,one_mul,sub_smul β α (U*V)]
  have ht : T * V = (1/η) • (η • (T * V)) := by
    rw [smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
  rw [ht,← smul_add (1/η) (η • (T*V)) (U*(A*V)-β • (U*V)),← add_sub_assoc,hh]
  congr 1
  abel

theorem change_flow (he : 0 < η)
    (hf : Evolves f η a b) (hg : Evolves g η a b)
    (hc : ContinuousOn g (Icc a b))
    (hm : ContinuousOn μ (Icc a b)) (hw : ContinuousOn γ (Icc a b))
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ S x)
    (heq : ∀ x ∈ Icc a b, η • deriv S x + S x * f x = g x * S x + γ x • S x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    S t * normEvol f μ η t s = normEvol g (fun x => μ x - γ x) η t s * S s := by
  let ν := fun x => μ x - γ x
  have hv : ContinuousOn ν (Icc a b) := hm.sub hw
  have ha : ContinuousOn (fun x => g x - ν x • (1:Op n)) (Icc a b) :=
    hc.sub (hv.smul continuousOn_const)
  refine matrix_unique (e := η) (Y := fun u => S u * normEvol f μ η u s)
    (W := fun u => normEvol g ν η u s * S s) ha hs ?_ ?_ ?_ ht
  · simp [normEvol,hf.self hs,hg.self hs]
  · intro x hx
    have hh := (hd x hx).hasDerivAt.hasDerivWithinAt.mul (normEvol_forward hf hm hx hs)
    rw [change_rule he (heq x hx)] at hh
    exact hh
  intro x hx
  have hh := (normEvol_forward hg hv hx hs).mul_const (S s)
  rw [op_smul_mul,mul_assoc] at hh
  exact hh

theorem change_rate (g : ℝ → Op n) (η : ℝ) (hm : ContinuousOn μ (Icc a b))
    (hv : ContinuousOn ν (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    normEvol g μ η t s =
      Real.exp ((∫ x in s..t, ν x - μ x)/η) • normEvol g ν η t s := by
  rw [normEvol,normEvol,smul_smul,← Real.exp_add,intervalIntegral.integral_sub
    (hv.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
    (hm.mono (uIcc_subset_Icc hs ht)).intervalIntegrable]
  congr 2
  ring

end Window
end ReturnLaws
