module

public import Statement
public import Proofs.AiryLift
public import Proofs.AiryPlane

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Oriented fundamental matrices on the two halves -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def column (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) (Y : ℕ → ℝ → ℝ) (x : ℝ) :=
  planeVec (S.value i h Y x) (S.velocity i h Y x)

private theorem det_identity (hp : 0 < p) (hh : 0 < h) (σ d A B U V : ℝ)
    (hw : A*V-U*B = 1) :
    (h^6*d*h⁻¹*B+σ/p*h*V)*(p*h⁻¹*A) - (p*h⁻¹*B)*(h^6*d*h⁻¹*A+σ/p*h*U) = σ := by
  calc
    _ = σ * (A*V-U*B) := by field_simp; ring
    _ = σ := by rw [hw,mul_one]

theorem column_det (hh : 0 < h) (hx : x ∈ S.span i) :
    area (S.column i h bi x) (S.column i h ai x) = S.σ := by
  simp only [area_apply,column,fst_planeVec,snd_planeVec]
  exact det_identity (pref_pos hx) hh _ _ _ _ _ _ (wronskian _)

theorem column_sol {Y : ℕ → ℝ → ℝ} (he : Equation (Y 0) (Y 1)) (hh : 0 < h)
    (hs : s ∈ S.span i) (ht : t ∈ S.span i) :
    evol (A (S.model i h)) (h^6) t s (S.column i h Y s) = S.column i h Y t := by
  have hc := A_cont (S.continuous_model i h)
  obtain ⟨h0,hd⟩ := evol_vector (e := h^6) hc hs (S.column i h Y s)
  refine Volterra.unique (B := fun u => (1/h^6) • A (S.model i h) u)
    (W := S.column i h Y) (hc.const_smul (1/h^6)) hs h0 hd ?_ ht
  intro x hx
  simp only [smul_apply,column,A_planeVec,planeVec_smul]
  exact ((value_dx he hh hx).smul_const (axis 0)).add
    ((velocity_dx he hh hx).smul_const (axis 1))

theorem transfer (hh : 0 < h) (hs : s ∈ S.span i) (ht : t ∈ S.span i) :
    evol (A (S.model i h)) (h^6) t s =
      S.σ • (plane (S.column i h ai t) (S.column i h bi s) -
        plane (S.column i h bi t) (S.column i h ai s)) := by
  apply ContinuousLinearMap.ext
  intro z
  have he := congrArg (evol (A (S.model i h)) (h^6) t s)
    (area_id _ _ z (column_det hh hs) S.square).symm
  simp only [smul_apply,sub_apply,plane_apply]
  simpa only [map_smul,map_sub,column_sol ai_equation hh hs ht,column_sol bi_equation hh hs ht] using he

end Side

end Airy
end ReturnLaws
