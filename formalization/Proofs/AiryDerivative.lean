module

public import Statement
public import Proofs.AiryDominated

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiation with respect to the real Airy argument -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

open Complex

theorem atom_x (n : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => atom n s z) (-atom (n+1) x z) x := by
  unfold atom cubic
  have hd : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 x := by
    simpa only [ofRealCLM_apply,ofReal_one] using! (ofRealCLM.hasDerivAt (x := x))
  apply (((hd.mul_const z).const_sub (z^3/3)).cexp.const_mul (z^n)).congr_deriv
  ring

theorem ray_x (hd : Sector d) (n : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun s => ray n s z d) (-ray (n+1) x z d) x := by
  let F := fun y t => d * atom n y (line z d t)
  let G := fun y t => -(d * atom (n+1) y (line z d t))
  obtain ⟨B,hB⟩ := atom_bound (isCompact_Icc (a := x-1) (b := x+1)) continuous_id'
    (continuous_const (y := z)) (continuous_const (y := d)) (fun _ _ => hd) (n+1)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y ∈ Icc (x-1) (x+1),
      ‖G y t‖ ≤ ‖d‖*B * Real.exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    unfold G
    rw [norm_neg,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB y hy _ (le_of_lt ht)) (norm_nonneg _)
  have hp : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ y ∈ Icc (x-1) (x+1),
      HasDerivAt (fun v => F v t) (G y t) y := by
    exact Eventually.of_forall fun t y _ => by
      simpa only [mul_neg] using (atom_x n (line z d t) y).const_mul d
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1))
    (Eventually.of_forall fun y => (ray_int hd n y z).aestronglyMeasurable)
    (ray_int hd n x z) (ray_int hd (n+1) x z).neg.aestronglyMeasurable hb
    ((integrableOn_exp_neg_Ioi 0).const_mul (‖d‖*B)) hp).2
  apply hh.congr_deriv
  simp only [G,ray,integral_neg]

def chord (n : ℕ) (d f : ℂ) (x : ℝ) := ray n x 0 f - ray n x 0 d

theorem chord_x (hd : Sector d) (hf : Sector f) (n : ℕ) (x : ℝ) :
    HasDerivAt (chord n d f) (-chord (n+1) d f x) x := by
  apply ((ray_x hf n 0 x).sub (ray_x hd n 0 x)).congr_deriv
  unfold chord
  ring

end Airy
end ReturnLaws
