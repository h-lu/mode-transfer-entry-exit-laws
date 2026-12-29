module

public import Statement
public import Proofs.SignedSimple
public import Proofs.LeaderAxis
public import Proofs.PoleCycle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The reciprocal sum detects the multiplicity of a signed-chain root -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Pole Polynomial

theorem gap_product (hz : (cp (G.circle m t)).eval z = 0) :
    ∏ i, gap G.slopes z t i = (G.corner m:ℂ) := by
  rw [hc.polynomial,sub_eq_zero] at hz
  exact hz

theorem gap_ne (hz : (cp (G.circle m t)).eval z = 0) (i : Fin k) :
    gap G.slopes z t i ≠ 0 :=
  Finset.prod_ne_zero_iff.mp ((hc.gap_product hz).trans_ne
    (Complex.ofReal_ne_zero.mpr hc.corner_ne)) i (Finset.mem_univ _)

theorem res_zero (hz : (cp (G.circle m t)).eval z = 0) :
    res (gap G.slopes z t) = 0 ↔ 1 < (cp (G.circle m t)).rootMultiplicity z := by
  let d := Branch.line G.slopes t
  have he : product d z = (G.corner m:ℂ) := hc.gap_product hz
  have hn := Complex.ofReal_ne_zero.mpr hc.corner_ne
  have hm := (Branch.monic G.dim_pos d (G.corner m)).ne_zero
  rw [hc.polynomial_eq,one_lt_rootMultiplicity_iff_isRoot hm]
  rw [IsRoot,eval_equation,show product (Branch.line G.slopes t) z = _ from he,sub_self,
    and_iff_right rfl,IsRoot,equation_deriv]
  change res (gap G.slopes z t) = 0 ↔ Branch.slope d z = 0
  rw [sum_formula (he.trans_ne hn),he,mul_eq_zero,or_iff_left hn]
  rfl

theorem leader_res (hl : Leader (G.circle m t) l 0) : res (gap G.slopes l t) ≠ 0 := by
  rw [Ne,hc.res_zero hl.root,hl.1]
  exact lt_irrefl _

theorem at_leader (hl : Leader (G.circle m t) l 0) : G.leading m t = (l:ℂ) := by
  by_contra hn
  have hh := hl.2 _ (hc.root t) hn
  rw [← hc.absc_eq,hl.absc_eq,sub_zero] at hh
  exact (lt_irrefl _) hh

end Chain

end Graded
end ReturnLaws
