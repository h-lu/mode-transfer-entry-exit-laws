module

public import Statement
public import Proofs.AiryEquation
public import Proofs.AiryDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The Airy equation from the boundary term of a ray integral -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

theorem atom_zero (hd : Sector d) (n : ℕ) (x : ℝ) (z : ℂ) :
    Tendsto (fun t => atom n x (line z d t)) atTop (𝓝 0) := by
  have hs := atom_tail (isCompact_singleton (x := (0:ℝ)))
    (continuous_const (y := x)) (continuous_const (y := z)) (continuous_const (y := d))
    (fun _ _ => hd) n
  exact squeeze_zero_norm' (hs.mono fun t ht => ht 0 rfl) Real.tendsto_exp_neg_atTop_nhds_zero

theorem second_moment (hd : Sector d) (x : ℝ) :
    ray 2 x 0 d - x * ray 0 x 0 d = -1 := by
  let F := fun t => atom 0 x (line 0 d t)
  let G := fun t => d * atom 2 x (line 0 d t) - x * (d * atom 0 x (line 0 d t))
  have he (t : ℝ) (_ : t ∈ Ici (0:ℝ)) : HasDerivAt F (G t) t := by
    have hh := line_deriv 0 d t
    unfold F G atom
    simp only [pow_zero,one_mul]
    apply ((((hh.pow 3).div_const 3).sub (hh.const_mul (x:ℂ))).cexp).congr_deriv
    simp only [cubic, Pi.sub_apply, Pi.pow_apply]
    ring
  have h₀ := ray_int hd 2 x 0
  have h₁ := (ray_int hd 0 x 0).const_mul (x:ℂ)
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto' he (h₀.sub h₁) (atom_zero hd 0 x 0)
  unfold G at hv
  rw [integral_sub h₀ h₁,integral_const_mul (x:ℂ)] at hv
  exact hv.trans (by simp [F,atom,cubic,line])

theorem chord_second (hd : Sector d) (hf : Sector f) (x : ℝ) :
    chord 2 d f x = x * chord 0 d f x := by
  unfold chord
  linear_combination (second_moment hf x) - (second_moment hd x)

theorem chord_equation (hd : Sector d) (hf : Sector f) (P : ℂ →L[ℝ] ℝ) :
    Equation (fun x => P (chord 0 d f x)) (fun x => -P (chord 1 d f x)) := by
  constructor
  · intro x
    simpa only [map_neg] using!
      P.hasFDerivAt.comp_hasDerivAt x (chord_x hd hf 0 x)
  intro x
  have hh := (P.hasFDerivAt.comp_hasDerivAt x (chord_x hd hf 1 x)).neg
  rw [map_neg,neg_neg,chord_second hd hf,← real_smul,map_smul,smul_eq_mul] at hh
  exact hh

end Airy
end ReturnLaws
