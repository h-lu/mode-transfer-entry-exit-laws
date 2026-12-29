module

public import Statement
public import Proofs.MovingClose
public import Proofs.RankShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Representation of rows in the reverse evolution -/

set_option synthInstance.maxHeartbeats 160000
open Asymptotics Lyapunov
namespace Moving
variable {n : ℕ} {a b d e t s x C K M : ℝ}

def pair (n : ℕ) : Vec n ≃L[ℝ] Row n :=
  (InnerProductSpace.toDual ℝ (Vec n)).toContinuousLinearEquiv

def adj (n : ℕ) : Op n ≃L[ℝ] Op n :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec n) (F := Vec n)).toContinuousLinearEquiv

theorem pair_apply (v w : Vec n) : pair n v w = ⟪v,w⟫ := rfl
theorem adj_apply (A : Op n) : adj n A = star A := rfl

theorem pair_swap (v : Vec n) (l : Row n) : pair n v ((pair n).symm l) = l v := by
  rw [pair_apply,real_inner_comm]
  change pair n ((pair n).symm l) v = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem pair_adj (A : Op n) (l : Row n) :
    (pair n).symm (l.comp A) = adj n A ((pair n).symm l) := by
  apply (pair n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext v
  rw [pair_apply,adj_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  change l (A v) = pair n ((pair n).symm l) (A v)
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem pair_act (A : Op n) (v w : Vec n) :
    pair n v (adj n A w) = pair n (A v) w := by
  rw [pair_apply,pair_apply,adj_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

namespace Frame

def dual (F : Frame n) : Frame n where
  V := fun x => (pair n).symm (F.L x)
  L := fun x => pair n (F.V x)
  B := fun x => adj n (F.B x)
  H := fun e x => -adj n (F.H e x)

variable {F : Frame n}


theorem dual_deriv (h : F.Regular a b d) (hx : x ∈ Icc a b) :
    deriv F.dual.L x = pair n (deriv F.V x) := by
  have hd := ((h.v _ hx).differentiableAt (by simp)).hasDerivAt
  exact ((pair n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd).deriv

theorem Regular.dual (h : F.Regular a b d)
    (hv : ∀ x ∈ Icc a b, F.B x (F.V x) = - F.V x)
    (hc : ∀ x ∈ Icc a b, F.L x (deriv F.V x) = F.L x (F.H 0 x (F.V x))) :
    F.dual.Regular a b (-d) := by
  constructor
  · rw [abs_neg,h.dir]
  · exact h.span
  · intro x hx
    exact (pair n).symm.contDiff.contDiffAt.comp x (h.l _ hx)
  · intro x hx
    exact (pair n).contDiff.contDiffAt.comp x (h.v _ hx)
  · intro x hx
    exact (adj n).contDiff.contDiffAt.comp x (h.block _ hx)
  · intro x hx
    exact (h.stable _ hx).adjoint
  · intro x hx
    exact ((adj n).contDiff.contDiffAt.comp (0,x) (h.pert _ hx)).neg
  · intro x hx
    exact (pair_swap _ _).trans (h.test _ hx)
  · intro x hx z
    change pair n (F.V x) (adj n (F.B x) z) = - pair n (F.V x) z
    rw [pair_act,hv _ hx,map_neg,neg_apply]
  · intro x hx
    rw [dual_deriv h hx]
    simp only [Frame.dual,neg_apply,map_neg,pair_act,pair_swap,hc _ hx,add_neg_cancel]

theorem Regular.dual_right (h : F.Regular a b d) (hx : x ∈ Icc a b) :
    F.dual.B x (F.dual.V x) = - F.dual.V x := by
  have hh : (F.L x).comp (F.B x) = - F.L x := by
    ext z
    exact h.left _ hx _
  change adj n (F.B x) ((pair n).symm (F.L x)) = - (pair n).symm (F.L x)
  rw [← pair_adj,hh,map_neg]

end Frame
end Moving
end ReturnLaws
