module

public import Statement
public import Proofs.WindowLimit
public import Proofs.WindowBlocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The first jet of the actual cubic reduction -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Reduction

theorem first_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ → E} (hd : ContDiffAt ℝ ∞ V 0) : coeff 1 V = deriv V 0 := by
  rw [coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
    (hd.of_le (by simp)) self_mem_Ici,iteratedDeriv_one]
  simp

theorem cubic_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : ℕ → E) :
    HasDerivAt (trunc 3 V) (V 1) 0 := by
  have hh (i : ℕ) := (hasDerivAt_pow i (0:ℝ)).smul_const (V i)
  have hd := HasDerivAt.fun_sum (u := Finset.range (3+1)) (fun i _ => hh i)
  apply hd.congr_deriv
  norm_num [Finset.sum_range_succ]

def moveJet (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  deriv (fun e => W.frame3 f e t) 0
def matrixJet (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  deriv (fun e => W.raw f e t) 0

theorem moving_zero (W : Window n) (f : ℝ → Op n) :
    W.frame3 f 0 = W.basis f := by
  funext t
  exact W.frame3_zero f t

theorem exact_zero (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.raw f 0 t = (W.basis f t).inverse * f t * W.basis f t :=
  (W.bundle (fun _ => f)).transformed_zero 3 0 t

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem moving_cd (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.frame3 f)) (0,t) := by
  have hd := ((h.near ht 3).self_of_nhds.2 3 le_rfl).basis_smooth
  exact hd.comp ((0:ℝ),t) (f := fun z : ℝ × ℝ => ((0:Vec 1),z)) (by fun_prop)

theorem exact_cd (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (fun e => W.raw f e t) 0 := by
  have hd := ((h.near ht 3).self_of_nhds.2 3 le_rfl).full_smooth
  simpa only [Function.comp_def, Graded.transformed,bundle,raw] using!
    hd.comp (0:ℝ) (f := fun e => ((0:Vec 1),e,t)) (by fun_prop)

theorem move_jet (ht : t ∈ Icc W.a W.b) :
    HasDerivAt (fun e => W.frame3 f e t) (W.moveJet f t) 0 :=
  (((h.moving_cd ht).comp (0:ℝ) (f := fun e => (e,t)) (by fun_prop)).differentiableAt
    (by simp)).hasDerivAt

theorem matrix_jet (ht : t ∈ Icc W.a W.b) :
    HasDerivAt (fun e => W.M f e t) (groupBlock 2 (W.matrixJet f t)) 0 := by
  have hd := cubic_jet (fun i => term 2 (fun _ => f) (W.basis f) 3 i t)
  apply hd.congr_deriv
  exact congrArg (groupBlock 2) (first_coeff (h.exact_cd ht))

theorem jet_split (ht : t ∈ Icc W.a W.b) :
    blockPart 2 (W.matrixJet f t) = W.matrixJet f t := by
  have hr := ((h.reduction 3).self_of_nhds.1.1 3 le_rfl).2 t ht
  unfold matrixJet
  rw [← first_coeff (h.exact_cd ht)]
  exact hr.2 1 (by decide)

end Family

end Window
end ReturnLaws
