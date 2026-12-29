module

public import Statement
public import Proofs.WindowLiftJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Zeroth and first-order intertwining for the lifted Airy model -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem state_zero (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    W.state f 0 t (W.M f 0 t v) = W.model f 0 t (W.state f 0 t v) := by
  have he := (h.fixed_sites ht).self_of_nhds.model_eq
  rw [op_zero_smul,zero_add] at he
  rw [← mul_apply_eq_comp,← he,mul_apply_eq_comp]

theorem lift_action (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    f t (W.liftState f t v) = W.liftState f t (W.model f 0 t v) := by
  obtain ⟨u,rfl⟩ := h.lift_all ht v
  rw [← h.state_zero ht,lift_apply (h.state_inv_zero ht),lift_apply (h.state_inv_zero ht),
    head_action (h.limit ht).split,M_zero]

theorem lift_correction (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    f t (W.liftJet f t v) = deriv (W.liftState f) t v +
      W.liftJet f t (W.model f 0 t v) + W.liftState f t (W.modelJet f t v) := by
  obtain ⟨u,rfl⟩ := h.lift_all ht v
  have hd := DFunLike.congr_fun (h.state_equation ht) u
  simp only [add_apply,mul_apply_eq_comp] at hd
  have hu := h.moving_equation ht u
  rw [h.lift_jet ht,map_add,h.lift_action ht,h.lift_space ht,h.lift_jet ht,
    h.state_zero ht,← lift_apply (h.state_inv_zero ht)] at hu
  have hr := congrArg (W.liftState f t) hd
  simp only [map_add] at hr
  apply add_right_cancel (b := W.liftState f t (W.model f 0 t (W.stateJet f t u)))
  rw [hu]
  calc
    _ = deriv (W.liftState f) t (W.state f 0 t u) +
        W.liftJet f t (W.model f 0 t (W.state f 0 t u)) +
        (W.liftState f t (deriv (W.state f 0) t u) +
          (W.liftState f t (W.stateJet f t (W.M f 0 t u)) +
            W.liftState f t (W.state f 0 t (groupBlock 2 (W.matrixJet f t) u)))) := by abel
    _ = _ := by rw [hr]; abel

end Family

end Window
end ReturnLaws
