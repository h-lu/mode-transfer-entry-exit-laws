module

public import Statement
public import Proofs.WindowFlow
public import Proofs.WindowEquation
public import Proofs.WindowCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact propagation on a pair interval with its two rate corrections -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def pairFlow (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  normEvol (W.M f η) (absc ∘ f) η

def wave (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  normEvol (Airy.A (W.Q f η)) (positiveRoot (W.Q f η)) η

structure Interval (W : Window n) (f : ℝ → Op n) (η : ℝ) : Prop where
  rank : 2 ≤ n
  pos : 0 < η
  sites : ∀ x ∈ Icc W.a W.b, W.SiteData f η x

namespace Interval
variable (h : W.Interval f η)
include h

theorem rate : ContinuousOn (absc ∘ f) (Icc W.a W.b) :=
  (absc_continuous (by have := h.rank; omega)).comp_continuousOn
    fun _ hx => (h.sites _ hx).current.continuousAt.continuousWithinAt

theorem trace : ContinuousOn (fun x => W.traceCoeff f η x/2) (Icc W.a W.b) :=
  fun _ hx => ((h.sites _ hx).trace.continuousAt.div_const _).continuousWithinAt

theorem potential : ContinuousOn (W.Q f η) (Icc W.a W.b) :=
  fun _ hx => (h.sites _ hx).potential.continuousAt.continuousWithinAt

theorem matrix : ContinuousOn (W.M f η) (Icc W.a W.b) :=
  fun _ hx => (h.sites _ hx).matrix.continuousAt.continuousWithinAt

theorem convertible (hs : s ∈ Icc W.a W.b) (ht : t ∈ Icc W.a W.b) :
    W.pairFlow f η t s =
      Real.exp ((∫ x in s..t, W.discrepancy f η x)/η) •
        ((W.state f η t).inverse * W.wave f η t s * W.state f η s) := by
  have hg := Airy.A_cont h.potential
  have he := change_flow (S := W.state f η) h.pos (evolves_of_continuous h.matrix η)
    (evolves_of_continuous hg η) hg h.rate h.trace
    (fun x hx => (h.sites x hx).state.differentiableAt (by simp))
    (fun x hx => (h.sites x hx).equation) hs ht
  rw [change_rate (μ := fun x => (absc ∘ f) x - W.traceCoeff f η x/2) _ _ (h.rate.sub h.trace) (Turning.root_cont h.potential) hs ht] at he
  have hv := congrArg (fun B => (W.state f η t).inverse * B) he
  rw [← mul_assoc,(h.sites t ht).inv.2,one_mul,op_smul_mul,op_mul_smul,← mul_assoc] at hv
  have hf : (fun x => positiveRoot (W.Q f η) x - ((absc ∘ f) x - W.traceCoeff f η x/2)) =
      W.discrepancy f η := by
    ext x
    rw [discrepancy,Function.comp_apply]
    ring
  rw [hf] at hv
  exact hv

end Interval

end Window
end ReturnLaws
