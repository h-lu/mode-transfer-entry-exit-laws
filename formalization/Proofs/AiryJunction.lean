module

public import Statement
public import Proofs.AiryConnection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Oscillatory interior columns and the two quarter turns -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

theorem principal_ray (hx : x ∈ S.span i) (hq : 0 < i.Q x) (h : ℝ) :
    S.principal i h leadB x = rayVec S.σ (fourth (i.Q x)) := by
  simp [principal,rayVec,leadB,(zeta_pos hx hq).le]

theorem principal_wave (hx : x ∈ S.span i) (hq : i.Q x < 0) (h : ℝ) :
    S.principal i h leadA x = wave S.σ (fourth (i.Q x)) (angle (fourth (S.zeta i x)/h)) := by
  simp [principal,wave,leadA,(zeta_neg hx hq).not_ge,unitPhase,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem angle_incident (hσ : S.σ = -1) (hs : 0 < i.Q (S.start i))
    (ht : i.Q (S.stop i) < 0) (h : ℝ) :
    angle (fourth (S.zeta i (S.stop i))/h) =
      theta i.Q (S.start i) (S.stop i)/h^6 + π/4 := by
  have hz := zeta_neg (S.last i) ht
  have hw := zeta_pos (S.first i) hs
  rw [angle,scaled_arc,phase (S.first i) (S.last i),hσ,
    rise_nonpos (neg_nonpos.mpr hw.le),rise,ite_eq_left (neg_nonneg.mpr hz.le),fourth_neg]
  ring

theorem angle_transmitted (hσ : S.σ = 1) (hs : i.Q (S.start i) < 0)
    (ht : 0 < i.Q (S.stop i)) (h : ℝ) :
    angle (fourth (S.zeta i (S.start i))/h) =
      theta i.Q (S.start i) (S.stop i)/h^6 + π/4 := by
  have hz := zeta_neg (S.first i) hs
  have hw := zeta_pos (S.last i) ht
  rw [angle,scaled_arc,phase (S.first i) (S.last i),hσ,
    rise_nonpos (neg_nonpos.mpr hw.le),rise,ite_eq_left (neg_nonneg.mpr hz.le),fourth_neg]
  ring

end Side

end Airy
end ReturnLaws
