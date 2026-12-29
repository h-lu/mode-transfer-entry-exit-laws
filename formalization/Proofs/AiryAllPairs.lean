module

public import Statement
public import Proofs.AiryFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One uniform estimate covering all subintervals including both turns -/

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

def pairCost (M : ℝ) := 2*kernelCost M + (2*kernelCost M)^2*(M*M)^2

theorem pairCost_pos (hm : 0 < M) : 0 < pairCost M := by
  have hp := kernelCost_pos hm
  unfold pairCost
  positivity

theorem all_envelope (hl : (leftSide a b 𝒦).Control i M) (hr : (rightSide a b 𝒦).Control i M)
    (hh : 0 < h) (hu : h ≤ 1) (hη : perturbSmall a b M (h^6)) :
    OnPairs a b fun s t => ‖actual i h t s‖ ≤ pairCost M*envelope i.Q h t*envelope i.Q h s := by
  intro s hs t ht
  have hp := envelope_pos i.Q hh t
  have hw := envelope_pos i.Q hh s
  have hc := kernelCost_pos hl.pos
  have hk : 2*kernelCost M*envelope i.Q h t*envelope i.Q h s ≤
      pairCost M*envelope i.Q h t*envelope i.Q h s := by
    unfold pairCost
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rcases le_total t i.mid with hl'|hl'
  · exact ((hl.comparison hh hu).bound ⟨hs.1,ht.1.trans hl'⟩ ⟨ht.1,hl'⟩ hη).trans hk
  rcases le_total i.mid s with hr'|hr'
  · exact ((hr.comparison hh hu).bound ⟨hr',hs.2⟩ ht hη).trans hk
  have hmid : envelope i.Q h i.mid ≤ M*M := hl.stop.envelope_bound hh
  have hm := envelope_pos i.Q hh i.mid
  have hu₁ : ‖actual i h t i.mid‖ ≤
      2*kernelCost M*envelope i.Q h t*envelope i.Q h i.mid :=
    (hr.comparison hh hu).bound ((rightSide a b 𝒦).first i) ⟨hl',ht.2⟩ hη
  have hu₂ : ‖actual i h i.mid s‖ ≤
      2*kernelCost M*envelope i.Q h i.mid*envelope i.Q h s :=
    (hl.comparison hh hu).bound ⟨hs.1,hr'⟩ ⟨hr',le_rfl⟩ hη
  rw [← i.product h hs ⟨hs.1.trans ht.1,ht.2⟩]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul hu₁ hu₂ (norm_nonneg _) (by positivity)).trans
  calc
    _ = (2*kernelCost M)^2*(envelope i.Q h i.mid)^2*envelope i.Q h t*envelope i.Q h s := by ring
    _ ≤ (2*kernelCost M)^2*(M*M)^2*envelope i.Q h t*envelope i.Q h s := by gcongr
    _ ≤ _ := by unfold pairCost; gcongr; exact le_add_of_nonneg_left (by positivity)

theorem all_pairs (hl : (leftSide a b 𝒦).Control i M) (hr : (rightSide a b 𝒦).Control i M)
    (hh : 0 < h) (hu : h ≤ 1) (hη : perturbSmall a b M (h^6)) :
    OnPairs a b fun s t => ‖actual i h t s‖ ≤ pairCost M*weight i.Q (h^6) t*weight i.Q (h^6) s := by
  intro s hs t ht
  apply (i.all_envelope hl hr hh hu hη s hs t ht).trans
  have hp := envelope_pos i.Q hh s
  have hw := weight_pos i.Q hh t
  have hc := pairCost_pos hl.pos
  gcongr <;> apply envelope_le _ hh

end Member

end Airy
end ReturnLaws
