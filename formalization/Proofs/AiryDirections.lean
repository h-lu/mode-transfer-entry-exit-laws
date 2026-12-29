module

public import Statement
public import Proofs.AiryMatching

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The incident and transmitted half-interval connection laws -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

theorem zeta_pos (hx : x ∈ S.span i) (hp : 0 < i.Q x) : 0 < S.zeta i x := by
  rw [zeta_potential hx]
  exact mul_pos (pow_pos (pref_pos hx) 4) hp

theorem zeta_neg (hx : x ∈ S.span i) (hn : i.Q x < 0) : S.zeta i x < 0 := by
  rw [zeta_potential hx]
  exact mul_neg_of_pos_of_neg (pow_pos (pref_pos hx) 4) hn

theorem attenuation_self (h r : ℝ) : attenuation h r r = 1 := by simp [attenuation]

theorem Control.incident (hc : S.Control i M) (hh : 0 < h) (hu : h ≤ 1)
    (hη : perturbSmall a b M (h^6)) (hσ : S.σ = -1)
    (hs : 0 < i.Q (S.start i)) (ht : i.Q (S.stop i) < 0) :
    ‖actual i h (S.stop i) (S.start i) - S.leading i h leadA leadB‖ ≤
      transitionCost a b M*h^6 := by
  have hz := zeta_pos (S.first i) hs
  have hw := rise_nonpos (zeta_neg (S.last i) ht).le
  apply hc.matching hh hu hη (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
    (Or.inr rfl) (Or.inl rfl) (hc.start.attenuated hz hh)
  rw [predicted,normalized hh (S.first i) (S.last i),growth (S.first i) (S.last i),
    hσ,hw,zero_sub,neg_neg,neg_one_mul,neg_neg,attenuation_self,one_smul]
  module

theorem Control.transmitted (hc : S.Control i M) (hh : 0 < h) (hu : h ≤ 1)
    (hη : perturbSmall a b M (h^6)) (hσ : S.σ = 1)
    (hs : i.Q (S.start i) < 0) (ht : 0 < i.Q (S.stop i)) :
    ‖actual i h (S.stop i) (S.start i) - S.leading i h leadB leadA‖ ≤
      transitionCost a b M*h^6 := by
  have hz := zeta_pos (S.last i) ht
  have hw := rise_nonpos (zeta_neg (S.first i) hs).le
  apply hc.matching hh hu hη (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
    (Or.inl rfl) (Or.inr rfl) (hc.stop.attenuated hz hh)
  rw [predicted,normalized hh (S.first i) (S.last i),growth (S.first i) (S.last i),
    hσ,hw,sub_zero,one_mul,attenuation_self,one_smul,one_smul]
  abel

end Side

end Airy
end ReturnLaws
