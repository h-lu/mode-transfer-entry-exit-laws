module

public import Statement
public import Proofs.FlowVariation
public import Proofs.Sylvester

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Reversibility and derivatives of the regularized flow -/

set_option synthInstance.maxHeartbeats 160000
namespace Flow.Solver
variable {E Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {v : Λ → ℝ → E → E}
    (S : Flow.Solver v) (p : Λ) (a : ℝ) (x : E) (b t : ℝ)

def transfer (a b : ℝ) (x : E) := S.run p a x b

theorem transfer_cd : ContDiff ℝ ∞ (S.transfer p a b) :=
  S.cd contDiff_const contDiff_const contDiff_id contDiff_const

theorem compose : S.run p b (S.run p a x b) t = S.run p a x t := by
  obtain ⟨_,hl⟩ := S.lip
  exact Flow.ivp_unique (hl p) (S.init p b _) (fun s _ => S.ode p b _ s) (fun s _ => S.ode p a x s)

theorem reset : S.transfer p b a ∘ S.transfer p a b = id := by
  ext y
  exact (S.compose p a y b a).trans (S.init p a y)

theorem transfer_deriv :
    (fderiv ℝ (S.transfer p b a) (S.transfer p a b x)).comp
      (fderiv ℝ (S.transfer p a b) x) = ContinuousLinearMap.id ℝ E := by
  have h := ((S.transfer_cd p b a).differentiable (by simp) (S.transfer p a b x)).hasFDerivAt.comp x
    ((S.transfer_cd p a b).differentiable (by simp) x).hasFDerivAt
  rw [S.reset] at h
  exact h.unique (hasFDerivAt_id _)

theorem invertible : (fderiv ℝ (S.transfer p a b) x).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := fderiv ℝ (S.transfer p b a) (S.transfer p a b x))
  · have h := S.transfer_deriv p b (S.transfer p a b x) a
    rw [← Function.comp_apply (f := S.transfer p b a),S.reset,id_eq] at h
    exact h
  exact S.transfer_deriv p a x b

theorem restrict (W : Set (Λ × ℝ × E)) (ho : IsOpen W) :
    ∃ T : Flow.Solver v, T.U = S.U ∩ W := by
  refine ⟨{ S with
    U := S.U ∩ W
    opened := S.opened.inter ho
    agrees := fun p t x h => S.agrees p t x h.1 },rfl⟩

end Flow.Solver
end ReturnLaws
