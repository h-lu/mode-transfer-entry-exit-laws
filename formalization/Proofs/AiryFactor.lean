module

public import Statement
public import Proofs.AiryJunction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact phase addition and rank-one factorization of the bridge -/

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

theorem pos_a : 0 < i.Q a := i.positive (.inl ⟨le_rfl,i.left⟩)
theorem pos_b : 0 < i.Q b := i.positive (.inr ⟨i.right,le_rfl⟩)
theorem neg_mid : i.Q i.mid < 0 := i.negative i.mid_between
theorem mid_mem : i.mid ∈ Icc a b := i.interior i.mid_between
include i in
theorem ordered : a < b := i.left.trans (i.gap.trans i.right)

theorem phase_add : theta i.Q a i.mid + theta i.Q i.mid b = theta i.Q a b := by
  have hg : ContinuousOn (fun x => Real.sqrt (max (-i.Q x) 0)) (Icc a b) :=
    ((continuous_id'.max (continuous_const (y := (0:ℝ)))).comp_continuousOn i.smooth.continuousOn.neg).sqrt
  exact intervalIntegral.integral_add_adjacent_intervals
    (hg.mono (uIcc_subset_Icc (left_mem_Icc.mpr i.ordered.le) i.mid_mem)).intervalIntegrable
    (hg.mono (uIcc_subset_Icc i.mid_mem (right_mem_Icc.mpr i.ordered.le))).intervalIntegrable

theorem leading_product (h : ℝ) :
    (rightSide a b 𝒦).leading i h leadB leadA * (leftSide a b 𝒦).leading i h leadA leadB =
      bridge i.Q a b (h^6) := by
  rw [leading,leading,principal_ray ((rightSide a b 𝒦).last i) i.pos_b,
    principal_ray ((leftSide a b 𝒦).first i) i.pos_a,principal_wave ((rightSide a b 𝒦).first i) i.neg_mid,
    principal_wave ((leftSide a b 𝒦).last i) i.neg_mid]
  apply connection i.pos_a i.pos_b (fourth_pos i.neg_mid.ne)
  rw [angle_incident (S := (leftSide a b 𝒦)) (i := i) rfl i.pos_a i.neg_mid,
    angle_transmitted (S := (rightSide a b 𝒦)) (i := i) rfl i.neg_mid i.pos_b,← i.phase_add]
  change theta i.Q a i.mid/h^6 + π/4 + (theta i.Q i.mid b/h^6 + π/4) = _
  ring

theorem rate_cont : ContinuousOn (positiveRoot i.Q) (Icc a b) :=
  (((continuous_id'.max (continuous_const (y := (0:ℝ)))).comp_continuousOn i.smooth.continuousOn)).sqrt

theorem propagates (η : ℝ) : Evolves (A i.Q) η a b :=
  evolves_of_continuous (A_cont i.smooth.continuousOn) η

theorem product (h : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    actual i h t i.mid * actual i h i.mid s = actual i h t s :=
  normEvol_chain (i.propagates _) i.rate_cont ht i.mid_mem hs

end Member

end Airy
end ReturnLaws
