module

public import Statement
public import Proofs.AiryTotal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A single constant and a common small-parameter range -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Member
variable (i : Member a b 𝒦)

open Side

theorem combined (hl : (leftSide a b 𝒦).Control i M) (hr : (rightSide a b 𝒦).Control i M)
    (hh : 0 < h) (hu : h ≤ 1) (hη : perturbSmall a b M (h^6))
    (hk : pairCost M ≤ C) (he : bridgeCost a b M ≤ C) :
    let W := normEvol (A i.Q) (positiveRoot i.Q) (h^6)
    Evolves (A i.Q) (h^6) a b ∧
    (OnPairs a b fun s t => ‖W t s‖ ≤ C*weight i.Q (h^6) t*weight i.Q (h^6) s) ∧
    ‖W b a - bridge i.Q a b (h^6)‖ ≤ C*h^6 := by
  refine ⟨i.propagates _,fun s hs t ht => ?_,(i.total hl hr hh hu hη).trans
    (mul_le_mul_of_nonneg_right he (by positivity))⟩
  exact (i.all_pairs hl hr hh hu hη s hs t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (weight_pos i.Q hh t).le)
      (weight_pos i.Q hh s).le)

theorem sixth (a b M : ℝ) : Small fun η =>
    ∃ h > 0, h ≤ 1 ∧ h^6 = η ∧ perturbSmall a b M (h^6) := by
  have ht : Tendsto (fun η : ℝ => kernelCost M * (residualCost M * η) * mass a b M)
      (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((ht'.const_mul (residualCost M)).const_mul (kernelCost M)).mul_const (mass a b M)
  unfold Small
  filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),ht.eventually (ge_mem_nhds
      (by norm_num : (0:ℝ) < 1/2))] with η hη hu hk
  have hp : 0 < η := hη
  have he : (η^(1/6:ℝ))^6 = η := by
    rw [← Real.rpow_mul_natCast hp.le,show (1/6:ℝ)*(↑(6:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  refine ⟨η^(1/6:ℝ),Real.rpow_pos_of_pos hp _,
    Real.rpow_le_one hp.le (le_of_lt hu) (by norm_num),he,?_⟩
  rw [he]
  exact hk

end Member

end Airy
end ReturnLaws
