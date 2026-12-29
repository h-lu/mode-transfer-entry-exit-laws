module

public import Statement
public import Proofs.SignedIntegrals
public import Proofs.SignedPolynomial
public import Proofs.ChainGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Identification of the real growth in the existing physical estimate -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem integrated_gain :
    (∫ t, G.gainRate k m (chainOrder k m) 0 t) =
      G.Jplus m * Real.cos (G.rotation m) := by
  have hi := hc.actions.2.2.2.2.2.1
  have he (t : ℝ) : G.gainRate k m (chainOrder k m) 0 t =
      (G.leading m t - ↑(G.envelope t)).re := by
    rw [hc.powers.origin,hc.pencil,hc.absc_eq,Complex.sub_re,Complex.ofReal_re]
  simp_rw [he]
  refine (integral_re hi).trans ?_
  change (∫ t, G.leading m t - ↑(G.envelope t)).re = _
  rw [hc.rotation_formula,mul_comm Complex.I,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero,mul_comm]

theorem physical (hh : 0 < h) :
    ∃ C > 0, ∀ tol > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      Growth (G.rate (chainOrder k m) S) (G.lam 0) u v S.α
        (G.Jplus m * Real.cos (G.rotation m)) C tol := by
  rw [← hc.integrated_gain]
  exact hc.powers.growth hh

end Chain

end Graded
end ReturnLaws
