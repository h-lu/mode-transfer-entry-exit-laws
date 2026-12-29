module

public import Statement
public import Proofs.LastJump

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The signed series gives the actual normalized evolution

Removing the free propagation reduces the last-switch recursion exactly
to the Picard recursion in the common statement. -/
namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {n k : ℕ} {a b e s t x M L : ℝ} {D : Blocks n k}

def interaction (D : Blocks n k) (e s x : ℝ) :=
  D.free e s x * D.coupling x * D.free e x s

namespace Bounded

theorem cInteraction (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b) :
    ContinuousOn (D.interaction e s) (Icc a b) :=
  ((h.cFree_rev e hs).mul h.cCoupling).mul (h.cFree e hs)

theorem free_interaction (h : D.Bounded a b M L) (e : ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.free e t s * D.interaction e s t = D.coupling t * D.free e t s := by
  rw [interaction,← mul_assoc,← mul_assoc,h.chain_free e ht hs ht,h.self_free e ht,one_mul]

theorem interaction_picard (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (p : ℕ) :
    D.free e s t * D.M e p t s = picard (D.interaction e s) 1 s p t := by
  induction p generalizing t with
  | zero => rw [M_zero,h.chain_free e hs ht hs,h.self_free e hs,picard]
  | succ p ih =>
    rw [h.M_succ e hs ht,picard,div_one,one_smul,op_integral_mul]
    case hf => exact cII (((h.cFree_rev e ht).mul h.cCoupling).mul (h.cM e hs p)) hs ht
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    have hx' := uIcc_subset_Icc hs ht hx
    rw [← ih hx',interaction,← mul_assoc,← mul_assoc,h.chain_free e hs ht hx',
      ← mul_assoc,mul_assoc _ (D.free e x s),h.chain_free e hx' hs hx',
      h.self_free e hx',mul_one]

theorem M_picard (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (p : ℕ) :
    D.M e p t s = D.free e t s * picard (D.interaction e s) 1 s p t := by
  rw [← h.interaction_picard e hs ht,← mul_assoc,h.chain_free e ht hs ht,h.self_free e ht,one_mul]

theorem interaction_solution (h : D.Bounded a b M L) (he : e ≠ 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    D.free e t s * evol (D.interaction e s) 1 t s = D.V e t s := by
  have hi := evolves_of_continuous (h.cInteraction e hs) 1
  apply matrix_unique (A := fun x => D.A e x - D.topRate x • 1)
    (Y := fun x => D.free e x s * evol (D.interaction e s) 1 x s)
    (W := fun x => D.V e x s) (e := e)
    ((h.cA e).sub (h.cTop.smul continuousOn_const)) hs
    (by rw [hi.self hs,h.self_free e hs,h.self_V e hs,mul_one]) _ (fun _ hx => h.dV e hx hs) ht
  intro x hx
  have dd := (h.dFree e hx hs).fun_mul (hi.forward hx hs)
  rw [div_one,one_smul,op_smul_mul,← mul_assoc (D.free e x s),
    h.free_interaction e hx hs] at dd
  have split : D.A e x - D.topRate x • 1 = D.generator e x + e • D.coupling x := by
    unfold generator
    abel
  have dist (X Y : Op n) : (1/e) • (X+Y) = (1/e) • X + (1/e) • Y := smul_add _ _ _
  rw [split,add_mul,dist,op_smul_mul,smul_smul,one_div,inv_mul_cancel₀ he,one_smul]
  simpa only [one_div,mul_assoc] using! dd

theorem hasSum_M (h : D.Bounded a b M L) (he : e ≠ 0) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : HasSum (fun p => D.M e p t s) (D.V e t s) := by
  have hv := evolves_of_continuous (h.cInteraction e hs) 1
  have su := (((hv s hs).2 t ht).1).of_norm.hasSum
  simp_rw [h.M_picard e hs ht,← h.interaction_solution he hs ht]
  exact (leftOp (D.free e t s)).hasSum su

end Bounded
end Blocks
end ReturnLaws
