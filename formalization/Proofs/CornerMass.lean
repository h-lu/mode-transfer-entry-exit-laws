module

public import Statement
public import Proofs.CornerCycle
public import Proofs.PoleMultiplicity
public import Proofs.RankShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Dual weights of any normalized real leading pair -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Pole

theorem row_sum (L : Row k) (V : Vec k) :
    (∑ i, L (axis i) * coordinate i V) = L V := by
  have hh := congrArg L (sum_axis V)
  rw [map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans hh

theorem mass_unique {H g : Fin k → ℂ} (h0 : i.val = 0) (hg : ∀ j, g j ≠ 0)
    (hr : res g ≠ 0) (hs : ∑ j, H j = 1)
    (he : ∀ j, H (finRotate k j)*g (finRotate k j) = H j*g j) (j) :
    mass g j = H j := by
  let z := H i*g i
  have hc : ∀ j, H j*g j = z := propagate (P := fun j => H j*g j = z)
    h0 rfl fun j hj => (he j).trans hj
  have hu (j) : H j = (g j)⁻¹*z := by
    rw [← hc j]
    field_simp [hg j]
  have hv : res g*z = 1 := by
    rw [res,Finset.sum_mul,← hs]
    exact Finset.sum_congr rfl fun j _ => (hu j).symm
  have hx : z = (res g)⁻¹ := by
    apply mul_left_cancel₀ hr
    rw [hv,mul_inv_cancel₀ hr]
  rw [hu j,hx,mass,div_eq_mul_inv]

namespace Chain
variable (hc : G.Chain m a b)
include hc
variable {V : Vec k} {L : Row k}

theorem unit_mass (hl : Leader (G.circle m t) l 0)
    (hu : UnitLine (G.circle m t) l V L) (j : Fin k) :
    mass (gap G.slopes l t) j = ↑(L (axis j) * coordinate j V) := by
  apply mass_unique (H := fun i => ↑(L (axis i) * coordinate i V))
    hc.lo (hc.gap_ne hl.root) (hc.leader_res hl) _ _ j
  · rw [← Complex.ofReal_sum,row_sum,hu.1.2.2,Complex.ofReal_one]
  intro i
  have h₁ := hc.eigen_cycle hu.1.1 i
  have h₂ := hc.dual_cycle hu.1.2.1 i
  simp only [gap,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 1
  linear_combination L (axis i) * h₁ - coordinate (finRotate k i) V * h₂


theorem unit_components (hl : Leader (G.circle m t) l 0)
    (hu : UnitLine (G.circle m t) l V L) (j : Fin k) : coordinate j V ≠ 0 := by
  have hz : mass (gap G.slopes l t) j ≠ 0 :=
    div_ne_zero (inv_ne_zero (hc.gap_ne hl.root j)) (hc.leader_res hl)
  rw [hc.unit_mass hl hu] at hz
  exact right_ne_zero_of_mul (Complex.ofReal_ne_zero.mp hz)

end Chain

end Graded
end ReturnLaws
