module

public import Statement
public import Proofs.MatchingResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Full signed matching at leading and arbitrary finite incident order -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
variable {χ ζ c N U : ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

include Z

theorem leading_match (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hβ : 0 < β) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, let P := D i
      β ≤ |P.incident δ| → P.Match X δ e χ (P.incident δ) C ξ := by
  obtain ⟨C,hC,ξ,hξ,h⟩ := F.uniform_arrival Z hr hx hδ hd hβ
  obtain ⟨_,hu⟩ := (F.boxes Z hr hx hδ hd ha hχ).exists
  obtain ⟨M,hM,hm⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨_,mul_pos (matchCost_pos hm) hC,ξ,hξ,?_⟩
  filter_upwards [hM,h] with e he hh i hi P hk
  exact (he _ hi).match_of (hh i hi hk)

theorem finite_match (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hi : i ∈ K)
    (ho : ∃ β > 0, (D i).Order X δ j β) :
    ∃ C > 0, ∃ ξ > 0, Small fun e =>
      (D i).Match X δ e χ ((D i).incidentAt X δ j e) C ξ := by
  obtain ⟨C,hC,ξ,hξ,h⟩ := F.incoming_match hr hi hx hδ hd ho
  obtain ⟨_,hu⟩ := (F.boxes Z hr hx hδ hd ha hχ).exists
  obtain ⟨M,hM,hm⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨_,mul_pos (matchCost_pos hm) hC,ξ,hξ,?_⟩
  filter_upwards [hM,h] with e he hh
  exact (he _ hi).match_of (E := (D i).incidentAt X δ j e) hh

theorem amp_subexp (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hη : 0 < η) :
    Small fun e => ∀ i ∈ K, let P := D i
      |P.amp δ e χ| ≤ Real.exp (η/e) ∧
      OnPairs P.a P.v fun t x => ‖P.V X δ e x t‖ ≤ Real.exp (η/e) := by
  obtain ⟨_,hu⟩ := (F.boxes Z hr hx hδ hd ha hχ).exists
  obtain ⟨M,hM,hm⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
  filter_upwards [hM,F.u_subexp Z hr hx hδ hd (half_pos hη),F.subexp hδ (hr.stop hx) hη,
    slack_small (half_pos hη) (matchCost M) one_pos] with e he hb hv hs i hi
  refine ⟨(he i hi).amp_bound.trans ?_,(hv i hi).2.2⟩
  have hc : matchCost M ≤ Real.exp ((η/2)/e) := by
    rw [← slack_inv,← one_div,le_div_iff₀ (slack_pos ..)]
    exact hs.le
  exact (mul_le_mul hc (hb i hi) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
