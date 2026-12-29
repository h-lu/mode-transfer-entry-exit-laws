module

public import Statement
public import Proofs.WindowLiftEquation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A normalized complex column and the lifted companion equation -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Turning

def evalColumn (J : Lift n) (q : ℂ) (i : Fin n) : ℂ :=
  ↑(coordinate i (J (axis 0))) + q*↑(coordinate i (J (axis 1)))

def headColumn (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  evalColumn (W.liftState f t) (W.waveNumber f t)

theorem model_left (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.model f 0 t (axis 0) = W.Q f 0 t • axis 1 + W.halfTrace f 0 t • axis 0 := by
  simp [model,Airy.A,outer,axis]

theorem model_right (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.model f 0 t (axis 1) = axis 0 + W.halfTrace f 0 t • axis 1 := by
  simp [model,Airy.A,outer,axis]

theorem jet_left (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.modelJet f t (axis 0) = W.potentialJet f t • axis 1 + W.traceJet f t • axis 0 := by
  simp [modelJet,outer,axis]

theorem jet_right (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.modelJet f t (axis 1) = W.traceJet f t • axis 1 := by
  simp [modelJet,outer,axis]

theorem wave_square (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    (W.waveNumber f t)^2 = ↑(W.Q f 0 t) := upper_sq _

theorem branch_eq (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.upperBranch f t = ↑(W.halfTrace f 0 t) + W.waveNumber f t := rfl

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem head_one (ht : t ∈ Icc W.a W.b) (i : Fin n) (hp : W.p t = coordinate i) :
    W.headColumn f t i = 1 := by
  simp only [headColumn,evalColumn,← hp,h.lift_row ht]
  simp [axis]

theorem head_eigen (ht : t ∈ Icc W.a W.b) (i : Fin n) :
    evalColumn ((f t).comp (W.liftState f t)) (W.waveNumber f t) i =
      W.upperBranch f t * W.headColumn f t i := by
  simp only [headColumn,evalColumn,ContinuousLinearMap.comp_apply,h.lift_action ht,
    model_left,model_right,map_add,map_smul,smul_eq_mul,branch_eq]
  push_cast
  rw [← wave_square]
  ring

end Family

end Window
end ReturnLaws
