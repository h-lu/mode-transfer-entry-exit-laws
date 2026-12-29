module

public import Statement
public import Proofs.SignedCentered

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The two action identities and positivity in chain coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem int_positive : Integrable (fun t => G.positive m t - G.envelope t) := by
  have hi := (hc.dev_integral (abs_pos.mpr hc.corner_ne).ne').1
  rw [hc.positive_dev] at hi
  exact hi.re

theorem j_pos : 0 < G.Jplus m := by
  have hp (t : ℝ) : 0 < G.positive m t - G.envelope t :=
    sub_pos.mpr (hc.above_sel t).1.1
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => (hp t).le) hc.int_positive).mpr
  have he : Function.support (fun t => G.positive m t - G.envelope t) = univ :=
    eq_univ_of_forall fun t => (hp t).ne'
  rw [he]
  simp

theorem half_sum : (G.Jplus m:ℂ) =
    action (G.profile G.lo (-1)) (Complex.ofReal |G.corner m|) +
    action (G.profile G.hi 1) (Complex.ofReal |G.corner m|) := by
  have hh := (hc.dev_integral (abs_pos.mpr hc.corner_ne).ne').2
  rw [hc.positive_dev,integral_complex_ofReal] at hh
  exact hh

theorem real_formula : G.Jplus m = |G.corner m| ^ (2/(k : ℝ)) / 2 *
    ((∫ y in Ioi 0, G.quad G.lo (-1) y) + ∫ y in Ioi 0, G.quad G.hi 1 y) := by
  apply Complex.ofReal_injective
  rw [hc.half_sum,hc.peak_before.scaled_quad hc.length (abs_pos.mpr hc.corner_ne),
    hc.peak_after.scaled_quad hc.length (abs_pos.mpr hc.corner_ne),quad_eq,quad_eq,
    ← Complex.ofReal_add,← mul_add]

theorem rotation_formula : (∫ t, G.leading m t - ↑(G.envelope t)) =
    Complex.exp (Complex.I * G.rotation m) * G.Jplus m := by
  rw [← hc.principal_dev,(hc.dev_integral hc.corner_ne).2,hc.half_sum,rotation]
  split_ifs with h
  · rw [hc.peak_before.rotate hc.length h,hc.peak_after.rotate hc.length h,mul_add]
  · simp [abs_of_nonneg (le_of_not_gt h)]

theorem actions : G.Actions m := by
  have hi := (hc.dev_integral hc.corner_ne).1
  rw [hc.principal_dev] at hi
  exact ⟨hc.int_positive,hc.j_pos,by rw [quad_eq]; exact (hc.peak_before.quadrature hc.length).1,
    by rw [quad_eq]; exact (hc.peak_after.quadrature hc.length).1,
    hc.real_formula,hi,hc.rotation_formula⟩

end Chain

end Graded
end ReturnLaws
