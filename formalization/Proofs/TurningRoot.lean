module

public import Statement
public import Proofs.Sylvester

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Moving simple scalar zeros and the extended divided difference -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

theorem branch [CompleteSpace E] (hs : ContDiffAt ℝ ∞ (Function.uncurry Q) (p,t))
    (hz : Q p t = 0) (hd : deriv (Q p) t ≠ 0) :
    ∃ L : E → ℝ, L p = t ∧ ContDiffAt ℝ ∞ L p ∧ ∀ᶠ e in 𝓝 p, Q e (L e) = 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hq : HasFDerivAt (Q p)
      (fderiv ℝ (Function.uncurry Q) (p,t) ∘L ContinuousLinearMap.inr ℝ E ℝ) t :=
    (hs.differentiableAt hn).hasFDerivAt.comp t (f := fun x => (p,x))
      ((hasFDerivAt_const p t).prodMk (hasFDerivAt_id _))
  have hi : (fderiv ℝ (Function.uncurry Q) (p,t) ∘L
      ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [← hq.fderiv]
    apply Reduction.invertible_of_trivial_kernel
    intro x hx
    have he : fderiv ℝ (Q p) t x = x * deriv (Q p) t := by
      rw [deriv,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
    rw [he] at hx
    exact (mul_eq_zero.mp hx).resolve_right hd
  refine ⟨hs.implicitFunction hn hi,hs.implicitFunction_apply_self hn hi,
    hs.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hs.eventually_apply_implicitFunction hn hi] with e he
  exact he.trans hz

def divide (Q : E → ℝ → ℝ) (L : E → ℝ) (e : E) := dslope (Q e) (L e)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem restore (Q : E → ℝ → ℝ) (L : E → ℝ) (p : E) (t : ℝ) :
    (t - L p) * divide Q L p t = Q p t - Q p (L p) :=
  sub_smul_dslope (Q p) (L p) t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem quotient (h : t ≠ L p) :
    divide Q L p t = (Q p t - Q p (L p)) / (t - L p) := by
  rw [divide,dslope_of_ne _ h,slope_def_field]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem at_root (Q : E → ℝ → ℝ) (L : E → ℝ) (p : E) :
    divide Q L p (L p) = deriv (Q p) (L p) := dslope_same _ _

end Turning
end ReturnLaws
