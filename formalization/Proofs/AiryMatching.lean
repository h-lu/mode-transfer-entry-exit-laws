module

public import Statement
public import Proofs.AiryEdgeError

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform endpoint comparison with the surviving rank-one term -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def modelCost (M : ℝ) := 4*edgeCost M*endCap M + M^6*(2*endCap M*endCap M)

def transitionCost (a b M : ℝ) :=
  2*(kernelCost M)^2*mass a b M*residualCost M*(M*M)*(M*M) + modelCost M

theorem transitionCost_pos (a b : ℝ) (hm : 0 < M) : 0 < transitionCost a b M := by
  have hp := edgeCost_pos hm
  have hq := endCap_pos hm
  have hr := residualCost_nonneg M
  have hs := mass_nonneg a b hm
  unfold transitionCost modelCost
  positivity

def perturbSmall (a b M η : ℝ) :=
  kernelCost M * (residualCost M * η) * mass a b M ≤ 1/2

def actual (i : (Member a b 𝒦)) (h t s : ℝ) := normEvol (A i.Q) (positiveRoot i.Q) (h^6) t s

def predicted (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h t s : ℝ) :=
  normEvol (A (S.model i h)) (positiveRoot i.Q) (h^6) t s

def leading (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) (L R : ℕ → ℝ → ℝ → ℝ) :=
  -plane (S.principal i h L (S.stop i)) (S.principal i h R (S.start i))

namespace Control
variable (hc : S.Control i M)
include hc

theorem leading_bound (h : ℝ) {L R : ℕ → ℝ → ℝ → ℝ}
    (hl : L = leadA ∨ L = leadB) (hr : R = leadA ∨ R = leadB) :
    ‖S.leading i h L R‖ ≤ 2*endCap M*endCap M := by
  rw [leading,norm_neg]
  apply (plane_bound _ _).trans
  have hp := endCap_pos hc.pos
  gcongr
  · exact hc.stop.principal_bound hl h
  · exact hc.start.principal_bound hr h

theorem matching (hh : 0 < h) (hu : h ≤ 1) (hη : perturbSmall a b M (h^6))
    {Y Z L R U V : ℕ → ℝ → ℝ → ℝ}
    (hy : Y = colA ∧ L = leadA ∨ Y = colB ∧ L = leadB)
    (hz : Z = colA ∧ R = leadA ∨ Z = colB ∧ R = leadB)
    (hu' : U = colA ∨ U = colB) (hv' : V = colA ∨ V = colB)
    (hd : |δ| ≤ M^6*h^6)
    (hmod : S.predicted i h (S.stop i) (S.start i) =
      -plane (S.frameCol i h Y (S.stop i)) (S.frameCol i h Z (S.start i)) +
        δ • plane (S.frameCol i h U (S.stop i)) (S.frameCol i h V (S.start i))) :
    ‖actual i h (S.stop i) (S.start i) - S.leading i h L R‖ ≤ transitionCost a b M*h^6 := by
  have hm := hc.pos
  have he := edgeCost_pos hm
  have hf := endCap_pos hm
  have hr := residualCost_nonneg M
  have hs := mass_nonneg a b hm
  have hp := envelope_pos i.Q hh (S.stop i)
  have hw := envelope_pos i.Q hh (S.start i)
  have hen : ‖actual i h (S.stop i) (S.start i) - S.predicted i h (S.stop i) (S.start i)‖ ≤
      2*(kernelCost M)^2*mass a b M*(residualCost M*h^6)*(M*M)*(M*M) := by
    apply ((hc.comparison hh hu).difference (S.first i) (S.last i) hη).trans
    gcongr
    · exact hc.stop.envelope_bound hh
    · exact hc.start.envelope_bound hh
  have hk : ‖plane (S.frameCol i h Y (S.stop i)) (S.frameCol i h Z (S.start i)) -
      plane (S.principal i h L (S.stop i)) (S.principal i h R (S.start i))‖ ≤
      2*(edgeCost M*h^6)*endCap M + 2*endCap M*(edgeCost M*h^6) := by
    apply (plane_error _ _ _ _).trans
    gcongr
    · exact hc.stop.frame_error hy hh
    · exact hc.start.frame_bound (hz.imp And.left And.left) hh hu
    · exact hc.stop.principal_bound (hy.imp And.right And.right) h
    · exact hc.start.frame_error hz hh
  have hv : ‖δ • plane (S.frameCol i h U (S.stop i)) (S.frameCol i h V (S.start i))‖ ≤
      M^6*h^6*(2*endCap M*endCap M) := by
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul hd _ (norm_nonneg _) (by positivity)
    apply (plane_bound _ _).trans
    gcongr
    · exact hc.stop.frame_bound hu' hh hu
    · exact hc.start.frame_bound hv' hh hu
  apply (norm_sub_le_norm_sub_add_norm_sub _ (S.predicted i h (S.stop i) (S.start i)) _).trans
  refine (add_le_add hen (d := 2*(edgeCost M*h^6)*endCap M + 2*endCap M*(edgeCost M*h^6) +
    M^6*h^6*(2*endCap M*endCap M)) ?_).trans_eq ?_
  · rw [hmod,leading,add_sub_right_comm,neg_sub_neg]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_sub_rev]; exact hk) hv)
  · unfold transitionCost modelCost
    ring
end Control

end Side

end Airy
end ReturnLaws
