module

public import Statement
public import Proofs.FlowVariation
public import Proofs.LayerVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Interchanging fast time and parameter derivatives at all orders -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ → E} {p : ℝ → E} {s t e : ℝ} {j k : ℕ}


def first (f : ℝ → ℝ → E) (e t : ℝ) := deriv (fun x => f x t) e
def variation (j : ℕ) (f : ℝ → ℝ → E) (e t : ℝ) := iteratedDeriv j (fun x => f x t) e

theorem first_cd (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (first f)) := by
  let A := fderiv ℝ (Function.uncurry f)
  have he : Function.uncurry (first f) = fun z => A z (1,0) := by
    funext ⟨e,t⟩
    exact ((h.differentiable (by simp) (e,t)).hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ => (x,t)) (l := Function.uncurry f) e
      ((hasDerivAt_id' e).prodMk (hasDerivAt_const e t))).deriv
  rw [he]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem variation_zero (f : ℝ → ℝ → E) : variation 0 f = f := by
  funext e t
  simp only [variation,iteratedDeriv_zero]

theorem variation_step (k : ℕ) (f : ℝ → ℝ → E) :
    variation (k+1) f = variation k (first f) :=
  funext fun _ => funext fun _ => congrFun iteratedDeriv_succ' _

theorem variation_cd (h : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (variation j f)) := by
  induction j generalizing f with
  | zero => rwa [variation_zero]
  | succ j ih => rw [variation_step]; exact ih (first_cd h)

theorem variation_deriv (h : ContDiff ℝ ∞ (Function.uncurry f))
    (hg : ∀ e, HasDerivAt (f e) (g e t) t) (e : ℝ) (j : ℕ) :
    HasDerivAt (variation j f e) (variation j g e t) t := by
  induction j generalizing f g with
  | zero => rw [variation_zero,variation_zero]; exact hg e
  | succ j ih =>
    rw [variation_step,variation_step]
    apply ih (first_cd h)
    intro x
    have he := Flow.mixed_deriv h x t
    rw [show (fun p => deriv (f p) t) = fun p => g p t from funext fun p => (hg p).deriv] at he
    exact he

theorem iter_clm (hp : ContDiff ℝ ∞ p) (L : E →L[ℝ] F) (j : ℕ) :
    iteratedDeriv j (fun e => L (p e)) = fun e => L (iteratedDeriv j p e) := by
  induction j generalizing p with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    have hd : ContDiff ℝ ∞ (deriv p) :=
      contDiff_iff_contDiffAt.mpr fun _ => cd_deriv hp.contDiffAt (by simp)
    have he : deriv (fun e => L (p e)) = fun e => L (deriv p e) := funext fun e =>
      (L.hasFDerivAt.comp_hasDerivAt e (hp.differentiable (by simp) e).hasDerivAt).deriv
    rw [iteratedDeriv_succ',he,ih hd,iteratedDeriv_succ']

end Layer
end ReturnLaws
