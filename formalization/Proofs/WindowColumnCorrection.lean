module

public import Statement
public import Proofs.WindowColumnDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The scalar transport coefficient as a solvability condition in the original system -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Turning
variable {v z : ℂ}

def correctionColumn (P J : Lift n) (q z : ℂ) (i : Fin n) : ℂ :=
  evalColumn P q i + z * ↑(coordinate i (J (axis 1)))

def update (W : Window n) (f : ℝ → Op n) (t : ℝ) (v : ℂ) :=
  ((W.potentialJet f t:ℂ)-v)/(2*W.waveNumber f t)

theorem coefficient (W : Window n) (f : ℝ → Op n) (t : ℝ) (v : ℂ) :
    ↑(W.traceJet f t) + W.update f t v + v/(2*W.waveNumber f t) =
      W.firstVariation f t := by
  rw [update,sub_div]
  change _ = ↑(W.traceJet f t) + ↑(W.potentialJet f t)/(2*W.waveNumber f t)
  abel

theorem update_eq (hn : W.waveNumber f t ≠ 0) (v : ℂ) :
    (W.potentialJet f t:ℂ) = v + 2*W.waveNumber f t*W.update f t v := by
  rw [update,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn),add_sub_cancel]

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem corrected (ht : t ∈ Icc W.a W.b)
    (he : (W.potentialJet f t:ℂ) = v + 2*W.waveNumber f t*z) (i : Fin n) :
    correctionColumn ((f t).comp (W.liftJet f t)) ((f t).comp (W.liftState f t))
        (W.waveNumber f t) z i -
      W.upperBranch f t * correctionColumn (W.liftJet f t) (W.liftState f t)
        (W.waveNumber f t) z i =
    W.columnRate f t v i + ((W.traceJet f t:ℂ) + z) * W.headColumn f t i := by
  simp only [correctionColumn,columnRate,headColumn,evalColumn,ContinuousLinearMap.comp_apply,
    h.lift_correction ht,h.lift_action ht,model_left,model_right,jet_left,jet_right,
    map_add,map_smul,smul_eq_mul,branch_eq]
  push_cast
  rw [← wave_square,he]
  ring

end Family

end Window
end ReturnLaws
