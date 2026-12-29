module

public import Statement
public import Proofs.AiryControl

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact scalar equation under the change of independent variable -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def model (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h x : ℝ) :=
  i.Q x + (h^6)^2 * (S.data.dd i x / S.pref i x)

theorem continuous_model (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) :
    ContinuousOn (S.model i h) (S.span i) :=
  (S.continuous_Q i).add (continuousOn_const.mul
    ((S.data.second.slope.slice i).div (S.data.first.self.slice i)
      fun _ hx => (pref_pos hx).ne'))

def value (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) (Y : ℕ → ℝ → ℝ) (x : ℝ) :=
  S.pref i x * h⁻¹ * Y 0 (S.zeta i x / h^4)

def velocity (S : Side a b 𝒦) (i : (Member a b 𝒦)) (h : ℝ) (Y : ℕ → ℝ → ℝ) (x : ℝ) :=
  h^6 * S.data.d i x * h⁻¹ * Y 0 (S.zeta i x / h^4) +
    S.σ / S.pref i x * h * Y 1 (S.zeta i x / h^4)

variable {Y : ℕ → ℝ → ℝ}

theorem value_dx (he : Equation (Y 0) (Y 1)) (hh : 0 < h) (hx : x ∈ S.span i) :
    HasDerivWithinAt (S.value i h Y) (1/h^6 * S.velocity i h Y x) (S.span i) x := by
  have hp := S.data.first.dx i x hx
  have hz := (zeta_deriv hx).div_const (h^4)
  apply ((hp.mul_const h⁻¹).mul ((he.first _).comp_hasDerivWithinAt x hz)).congr_deriv
  unfold velocity
  have hn := pref_pos hx
  dsimp [Function.comp_def]
  field_simp

private theorem velocity_identity (hp : 0 < p) (hh : 0 < h) (hs : σ^2 = 1)
    (d dd U V : ℝ) :
    h^6 * dd * h⁻¹ * U + h^6 * d * h⁻¹ * (V*(σ/p^2/h^4)) +
      ((0*p-σ*d)/p^2*h*V + σ/p*h*(p^4*q/h^4*U*(σ/p^2/h^4))) =
    1/h^6*((q+(h^6)^2*(dd/p))*(p*h⁻¹*U)) := by
  field_simp
  linear_combination (p^3*q*U) * hs

theorem velocity_dx (he : Equation (Y 0) (Y 1)) (hh : 0 < h) (hx : x ∈ S.span i) :
    HasDerivWithinAt (S.velocity i h Y)
      (1/h^6 * (S.model i h x * S.value i h Y x)) (S.span i) x := by
  have hp := S.data.first.dx i x hx
  have hd := S.data.second.dx i x hx
  have hz := (zeta_deriv hx).div_const (h^4)
  have h1 := ((hd.const_mul (h^6)).mul_const h⁻¹).mul ((he.first _).comp_hasDerivWithinAt x hz)
  have h2 := (((hasDerivWithinAt_const x (S.span i) S.σ).div hp
    (pref_pos hx).ne').mul_const h).mul ((he.second _).comp_hasDerivWithinAt x hz)
  apply (h1.add h2).congr_deriv
  unfold value model
  dsimp [Function.comp_def]
  rw [zeta_potential hx]
  exact velocity_identity (pref_pos hx) hh S.square _ _ _ _

end Side

end Airy
end ReturnLaws
