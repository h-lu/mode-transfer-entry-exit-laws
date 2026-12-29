module

public import Statement
public import Proofs.PhysicalDilation
public import Proofs.WindowPerturb

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Sharp dilation cost on subintervals and the exact extreme matrix entry -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

open Window

def windowCost (k : ℕ) (S : Scale q) := (S.α^(k-1))⁻¹ * boundRoot S.η ^ 2

theorem Tiny.window_large (hS : Tiny S) (k : ℕ) : 1 ≤ windowCost k S :=
  one_le_mul_of_one_le_of_one_le
    ((one_le_inv₀ (pow_pos hS.pos _)).mpr (pow_le_one₀ hS.pos.le hS.alpha))
    (one_le_pow₀ (root_one hS.eta_pos hS.fast))

theorem Tiny.window_rough (hS : Tiny S) (hk : 1 ≤ k) : windowCost k S ≤ (S.e^k)⁻¹ := by
  have ha := pow_le_pow_left₀ hS.eps.le hS.e_alpha (k-1)
  have he := (root_square hS.eta_pos hS.fast).trans ((inv_le_inv₀ hS.eta_pos hS.eps).mpr hS.e_eta)
  unfold windowCost
  refine (mul_le_mul ((inv_le_inv₀ (pow_pos hS.pos _) (pow_pos hS.eps _)).mpr ha)
    he (sq_nonneg _) (inv_pos.mpr (pow_pos hS.eps _)).le).trans_eq ?_
  rw [← mul_inv,← pow_succ,Nat.sub_add_cancel hk]

theorem window_cost_eq (he : 0 < e) (hk : 1 ≤ k) (m : ℕ) :
    windowCost k (chainScale k m e) = e^(-pairBound k (exponent k m)) := by
  let w := exponent k m
  have hη : (chainScale k m e).η = e^((1:ℝ)-w*2) := by
    change e / (e^w)^2 = _
    rw [Real.rpow_sub he,Real.rpow_one,← Real.rpow_mul_natCast he.le]
    norm_num
  have hh : ((chainScale k m e).α^(k-1))⁻¹ = e^(-(w*((k:ℝ)-1))) := by
    change ((e^w)^(k-1))⁻¹ = _
    rw [← Real.rpow_mul_natCast he.le,Nat.cast_sub hk,Nat.cast_one,Real.rpow_neg he.le]
  rw [windowCost,hh,boundRoot,hη,← Real.rpow_mul he.le,← Real.rpow_mul_natCast he.le,
    ← Real.rpow_add he]
  unfold pairBound w
  congr 1
  push_cast
  ring

theorem Short.weights_sharp (hs : G.Short k a b) (hS : Tiny S) :
    ‖(G.weights S.α).inverse‖ ≤ ‖array g‖ * (S.α^(k-1))⁻¹ := by
  let D := fun i => S.α^G.level i
  change ‖(diagOp D).inverse‖ ≤ _
  rw [diag_inverse (fun i => (pow_pos hS.pos _).ne')]
  refine norm_diag_le (inv_nonneg.mpr (pow_nonneg hS.pos.le _)) fun i => ?_
  have hd : 0 < D i := pow_pos hS.pos _
  rw [abs_of_pos (inv_pos.mpr hd),inv_le_inv₀ hd (pow_pos hS.pos _)]
  exact pow_le_pow_of_le_one hS.pos.le hS.alpha (by have := hs.level i; omega)

theorem Short.extreme_entry (hs : G.Short k a b) (ha : 0 < α) (X : Op g) :
    mat (G.weights α * X * (G.weights α).inverse) G.hi G.lo =
      α^(k-1) * mat X G.hi G.lo := by
  let D := fun i => α^G.level i
  change mat (diagOp D * X * (diagOp D).inverse) _ _ = _
  rw [diag_inverse (fun i => (pow_pos ha _).ne'),mul_diag,diag_mul]
  simp [D,hs.low,hs.high]

theorem entry_norm (X : Op g) (i j : Fin g) : |mat X i j| ≤ ‖X‖ := by
  rw [mat_entry]
  exact (coord_le (X (axis j)) i).trans ((X.le_opNorm (axis j)).trans_eq (by simp))

end Graded
end ReturnLaws
