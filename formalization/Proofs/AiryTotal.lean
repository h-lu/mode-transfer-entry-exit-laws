module

public import Statement
public import Proofs.AiryAllPairs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Full-span operator error for the actual two-turn evolution -/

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

def bridgeCost (a b M : ℝ) :=
  transitionCost a b M * (2*kernelCost M*(M*M)*(M*M)) +
    (2*endCap M*endCap M) * transitionCost a b M

theorem bridgeCost_pos (a b : ℝ) (hm : 0 < M) : 0 < bridgeCost a b M := by
  have ht := transitionCost_pos a b hm
  have hk := kernelCost_pos hm
  have he := endCap_pos hm
  unfold bridgeCost
  positivity

private theorem mul_error (X Y U V : Op 2) :
    ‖X*Y-U*V‖ ≤ ‖X-U‖*‖Y‖ + ‖U‖*‖Y-V‖ := by
  have he : X*Y-U*V = (X-U)*Y+U*(Y-V) := by
    rw [sub_mul X U Y,mul_sub U Y V]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem total (hl : (leftSide a b 𝒦).Control i M) (hr : (rightSide a b 𝒦).Control i M)
    (hh : 0 < h) (hu : h ≤ 1) (hη : perturbSmall a b M (h^6)) :
    ‖actual i h b a - bridge i.Q a b (h^6)‖ ≤ bridgeCost a b M*h^6 := by
  have hm := hl.pos
  have ht := transitionCost_pos a b hm
  have hk := kernelCost_pos hm
  have he := endCap_pos hm
  have hs : ‖actual i h i.mid a‖ ≤ 2*kernelCost M*(M*M)*(M*M) := by
    apply ((hl.comparison hh hu).bound ((leftSide a b 𝒦).first i) ((leftSide a b 𝒦).last i) hη).trans
    have hw := envelope_pos i.Q hh ((leftSide a b 𝒦).start i)
    gcongr
    · exact hl.stop.envelope_bound hh
    · exact hl.start.envelope_bound hh
  have hu₁ : ‖actual i h b i.mid - (rightSide a b 𝒦).leading i h leadB leadA‖ ≤ transitionCost a b M*h^6 :=
    hr.transmitted hh hu hη rfl i.neg_mid i.pos_b
  have hu₂ : ‖actual i h i.mid a - (leftSide a b 𝒦).leading i h leadA leadB‖ ≤ transitionCost a b M*h^6 :=
    hl.incident hh hu hη rfl i.pos_a i.neg_mid
  rw [← i.product h (left_mem_Icc.mpr i.ordered.le) (right_mem_Icc.mpr i.ordered.le),
    ← i.leading_product]
  exact (mul_error _ _ _ _).trans ((add_le_add (mul_le_mul hu₁ hs (norm_nonneg _)
    (by positivity)) (mul_le_mul (hr.leading_bound h (Or.inr rfl) (Or.inl rfl)) hu₂
    (norm_nonneg _) (by positivity))).trans_eq (by unfold bridgeCost; ring))

end Member

end Airy
end ReturnLaws
