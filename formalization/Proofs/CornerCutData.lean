module

public import Statement
public import Proofs.CornerScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Homogeneity and exterior leaders at the two moving cuts -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Window
local notation "F" => G.circle m

theorem homogeneous_cuts (hh : 0 < h) (hf : G.Homogeneous m a b) :
    ∃ C > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      let s := S.t G.c u
      let t := S.t G.c v
      s ≤ t ∧ EqOn (G.signedF m e) F (Icc s t) ∧
      ∀ ws P, G.Pieces (chainOrder k m) S ws u v P →
        |G.rightValue m t - G.leftValue m s - Real.log (G.Cplus m)| ≤ C * S.η := by
  obtain ⟨C,hC,h₀⟩ := hc.endpoint_error hh
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀,hf,hc.power_error] with e he hf' hα u v hu S s t
  obtain ⟨hs,ht,_⟩ := scaled_ends (S := S) hα.1 hh hu
  have hst : s ≤ t := (hs.trans ht).le
  have hF : EqOn (G.signedF m e) F (Icc s t) := by
    apply hf'.mono
    exact Icc_subset_Icc
      (div_le_div_of_nonneg_right (sub_le_sub hu.1.1 le_rfl) hα.1.le)
      (div_le_div_of_nonneg_right (sub_le_sub hu.2.2 le_rfl) hα.1.le)
  refine ⟨hst,hF,fun ws P hp => ?_⟩
  have hr := exterior_eqOn hp.1 hF
  apply he u v hu
  · exact (hr.2 s ⟨left_mem_Icc.mpr hst,fun W hw hx => (hp.2 W hw).1.asymm hx.1⟩).1
  exact (hr.2 t ⟨right_mem_Icc.mpr hst,fun W hw hx => (hp.2 W hw).2.1.asymm hx.2⟩).1

end Chain

end Graded
end ReturnLaws
