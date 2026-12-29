module

public import Statement
public import Proofs.SectionProjection
public import Proofs.MatchingResidual
public import Proofs.EntranceMargin
public import Proofs.CarryMatching

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform matching at a fixed finite order on the moving eligible set -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)
include Z

theorem uniform_finite_match (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (j : ℕ) (hβ : 0 < β) :
    ∃ B > 0, (∀ i ∈ K, |(D i).E X δ j| ≤ B) ∧ ∃ C > 0, ∃ ξ > 0, Small fun e =>
      ∀ i ∈ K, (D i).Order X δ j β → (D i).Match X δ e χ ((D i).incidentAt X δ j e) C ξ := by
  obtain ⟨l,hl,hs⟩ := R.base.margin_section hx H.damping
  have hs' := fun i (hi : i ∈ K) => (hs i hi).1
  obtain ⟨B,hB,h₀,U,_,hu⟩ := F.uniform_vector Z hr hx hδ hd hl hs' j
  let A := max B (U/β)
  have hA : 0 < A := lt_max_of_lt_left hB
  have h₁ : U ≤ A*β := (div_le_iff₀ hβ).mp (le_max_right ..)
  obtain ⟨C,hC,ξ,hξ,hh⟩ := F.matching Z hr hx hδ hd hs' hA
  obtain ⟨_,hv⟩ := (F.boxes Z hr hx hδ hd ha hχ).exists
  obtain ⟨M,hM,hm⟩ := (hv.and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨B,hB,h₀,_,mul_pos (matchCost_pos hm) hC,ξ,hξ,?_⟩
  filter_upwards [hM,hu,hh,Ioo_mem_nhdsGT one_pos] with e he hb h he₁ i hi ho
  apply (he i hi).match_of (h i hi _ ?_)
  constructor
  · rw [incidentAt,abs_mul,abs_of_pos (pow_pos he₁.1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ he₁.1.le he₁.2.le)).trans
      ((h₀ i hi).trans (le_max_left ..))
  apply (hb i hi ho.1).trans
  change U*e^(j+1) ≤ A * (e*|e^j * (D i).E X δ j|)
  rw [abs_mul,abs_of_pos (pow_pos he₁.1 _)]
  exact (mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left ho.2 hA.le))
    (pow_pos he₁.1 (j+1)).le).trans_eq (by ring)

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
