module

public import Statement
public import Proofs.AiryCoordinate
public import Proofs.AiryRise

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact growth and oscillating actions on each oriented side -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

theorem continuous_Q (S : Side a b 𝒦) (i : (Member a b 𝒦)) : ContinuousOn i.Q (S.span i) :=
  i.smooth.continuousOn.mono (S.sub i)

theorem continuous_root (S : Side a b 𝒦) (i : (Member a b 𝒦)) :
    ContinuousOn (positiveRoot i.Q) (S.span i) :=
  (((continuous_id'.max (continuous_const (y := (0:ℝ)))).comp_continuousOn (S.continuous_Q i))).sqrt

theorem rate_deriv (hx : x ∈ S.span i) :
    HasDerivWithinAt (fun t => S.σ * rise (S.zeta i t)) (positiveRoot i.Q x) (S.span i) x := by
  have hp := pref_pos hx
  apply (((rise_deriv _).comp_hasDerivWithinAt x (zeta_deriv hx)).const_mul S.σ).congr_deriv
  rw [zeta_potential hx,lift_root,positiveRoot]
  field_simp
  linear_combination (Real.sqrt (max (i.Q x) 0)) * S.square

theorem phase_deriv (hx : x ∈ S.span i) :
    HasDerivWithinAt (fun t => -S.σ * rise (-S.zeta i t))
      (Real.sqrt (max (-i.Q x) 0)) (S.span i) x := by
  have hp := pref_pos hx
  apply (((rise_deriv _).comp_hasDerivWithinAt x (zeta_deriv hx).neg).const_mul
    (-S.σ)).congr_deriv
  rw [Pi.neg_apply,zeta_potential hx,← mul_neg,lift_root]
  field_simp
  linear_combination (Real.sqrt (max (-i.Q x) 0)) * S.square

theorem growth (hx : x ∈ S.span i) (hy : y ∈ S.span i) :
    (∫ t in x..y, positiveRoot i.Q t) = S.σ * (rise (S.zeta i y)-rise (S.zeta i x)) := by
  rw [mul_sub]
  exact interval_delta (S.continuous_root i) (fun _ hu => rate_deriv hu) hx hy

theorem phase (hx : x ∈ S.span i) (hy : y ∈ S.span i) :
    theta i.Q x y = -S.σ * (rise (-S.zeta i y)-rise (-S.zeta i x)) := by
  rw [mul_sub]
  exact interval_delta (g := fun t => Real.sqrt (max (-i.Q t) 0))
    ((continuous_id'.max (continuous_const (y := (0:ℝ)))).comp_continuousOn
      (S.continuous_Q i).neg).sqrt (fun _ hu => phase_deriv hu) hx hy

theorem positive_change (hx : x ∈ S.span i) (hy : y ∈ S.span i) (hle : x ≤ y) :
    |rise (S.zeta i y)-rise (S.zeta i x)| = ∫ t in x..y, positiveRoot i.Q t := by
  have hh : 0 ≤ ∫ t in x..y, positiveRoot i.Q t :=
    intervalIntegral.integral_nonneg hle fun _ _ => Real.sqrt_nonneg _
  rw [growth hx hy] at hh ⊢
  exact (by rw [abs_mul,S.abs_sign,one_mul] :
    |rise (S.zeta i y)-rise (S.zeta i x)| =
      |S.σ * (rise (S.zeta i y)-rise (S.zeta i x))|).trans (abs_of_nonneg hh)

end Side

end Airy
end ReturnLaws
