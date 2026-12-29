module

public import Statement
public import Proofs.MixedScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Changing the normalizing rate inside a strict pair of mixed weights -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

variable {m : ℕ} {G : Graded n k 0}

theorem weight_room (hχ : 0 < χ) (hc : 0 < c) (hb : P.Budget χ c) :
    ∃ η > 0, Weight ({0} : Set (Vec 0)) (fun _ => P) (χ-η) ∧
      Weight ({0} : Set (Vec 0)) (fun _ => P) (χ+η) := by
  let η := min (χ/2) (c/2)
  have he : 0 < η := lt_min (half_pos hχ) (half_pos hc)
  have h₁ : η ≤ χ/2 := min_le_left ..
  have h₂ : η ≤ c/2 := min_le_right ..
  refine ⟨η,he,⟨by linarith,c,hc,fun _ _ x hx => ?_⟩,
    ⟨by positivity,c/2,half_pos hc,fun _ _ x hx => ?_⟩⟩
  · linarith only [hb x hx,he]
  linarith only [hb x hx,h₂]

theorem signed_mixed (hu : P.u ≤ P.v) (he : 0 < e)
    (ha : |(P.signedRate G m).action e P.u - P.action e P.u| ≤ η)
    (hl : P.Mixed δ e (χ-η) (P.reference δ e (χ-η)))
    (hr : P.MixedData X δ e (χ+η) C ξ) :
    (P.signedRate G m).MixedData X δ e χ C ξ ∧
    (P.signedRate G m).rawAmp δ χ e = P.rawAmp δ (χ-η) e := by
  let A := P.signedRate G m
  have hw (x : ℝ) : P.weight e (χ-η) x ≤ A.weight e χ x ∧
      A.weight e χ x ≤ P.weight e (χ+η) x := by
    have hx : |A.action e P.u - P.action e P.u| ≤ η := ha
    change Real.exp ((P.action e P.u + (χ-η) + (∫ t in P.u..x, P.ν t))/e) ≤
        Real.exp ((A.action e P.u + χ + (∫ t in P.u..x, P.ν t))/e) ∧
      Real.exp ((A.action e P.u + χ + (∫ t in P.u..x, P.ν t))/e) ≤
        Real.exp ((P.action e P.u + (χ+η) + (∫ t in P.u..x, P.ν t))/e)
    constructor <;> apply Real.exp_le_exp.mpr <;> apply div_le_div_of_nonneg_right _ he.le <;>
      linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hm : A.Mixed δ e χ (P.reference δ e (χ-η)) :=
    ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,fun x hx => (hl.2.2.2.2 x hx).trans (hw x).1⟩
  have hh : A.Mixed δ e χ (A.reference δ e χ) := Classical.epsilon_spec ⟨_,hm⟩
  have hq (Y) (hy : A.Mixed δ e χ Y) := hr.2.1 Y
    ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,fun x hx => (hy.2.2.2.2 x hx).trans (hw x).2⟩
  have ht := hq _ hh
  have hi := left_mem_Icc.mpr hu
  refine ⟨⟨hh,fun Y hy => ⟨(hq _ hy).1.trans ht.1.symm,(hq _ hy).2.trans ht.2.symm⟩,
    ?_,fun x hx => ⟨(hw x).2.trans (hr.2.2.2 x hx).1,?_⟩⟩,?_⟩
  · exact (congrArg norm (ht.2 hi)).le.trans hr.2.2.1
  · exact (congrArg (fun w => ‖w-P.star X δ e‖) (ht.1 hx)).le.trans (hr.2.2.2 x hx).2
  exact congrArg (fun y => P.l P.u ((P.incoming δ e).y P.u - y))
    ((ht.2 hi).trans ((hq _ hm).2 hi).symm)

end Passage
end ReturnLaws
