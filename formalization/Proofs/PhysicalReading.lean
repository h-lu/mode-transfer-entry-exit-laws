module

public import Statement
public import Proofs.PhysicalLog
public import Proofs.ReturnMatchCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Scaled cost after the cancellation of the chosen physical normalization -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

/-- All estimates refer to one scale and a single normalization on the
fixed cut. The tested scalar T may vanish. W bounds the integrated change. -/
structure Reading (P : Passage n d 1) (S : Scale q) (f : ℝ → ℝ)
    (γ δ χ M μ C τ p T H W tol : ℝ) : Prop extends P.HitControl γ δ S.e χ M μ where
  tiny : Tiny S
  radius₀ : 0 < δ
  reserve : 0 < μ
  constant : 0 < C
  budget : 4*μ ≤ τ
  tail : Passage.slack (τ/2) S.e ≤ S.e
  relative : 2*C*S.e ≤ 1/2
  matched : |P.amp δ S.e χ - P.retune f S.e (p*T)| ≤
    C * (S.e * |P.retune f S.e (p*T)| + Passage.slack τ S.e)
  interval : IntervalIntegrable f volume (P.left onlyCut) (P.right onlyCut)
  bound : |H| ≤ W
  change : |P.cutShift f - S.α^2 * H| ≤ tol*S.α^2
  lower : ↑(-1:ℝ) ≤ loss S.η T
  nonzero : p ≠ 0
  price : |costReal S.e p| ≤ tol*S.α^2
  space : S.α^2 ≤ tol
  fast : S.η ≤ tol
  smallTol : tol ≤ 1

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p T H W tol)
include h

theorem unit : 0 < tol := h.tiny.eta_pos.trans_le h.fast

theorem spatial : S.e ≤ tol*S.α^2 := (div_le_iff₀ (pow_pos h.tiny.pos _)).mp h.fast

theorem oldShift : |P.cutShift (P.rate S.e)| ≤ μ := by
  have hc := h.rate.action_close (h.side.entry.finish h.side.b_mem).1
  rwa [h.rate.one_cut h.side.entry h.side.b_mem,add_sub_cancel_left] at hc

theorem phase (ht : T ≠ 0) :
    |costReal S.e (P.retune f S.e (p*T)) - P.cutShift (P.rate S.e)
        - S.α^2 * (-S.η * Real.log |T| - H)| ≤ 2*tol*S.α^2 := by
  rw [cut_cost h.tiny h.nonzero ht]
  have hh := abs_sub_le (costReal S.e p) 0 (P.cutShift f - S.α^2*H)
  rw [sub_zero,zero_sub,abs_neg] at hh
  exact le_trans (le_of_eq (congrArg abs (by ring)))
    (hh.trans ((add_le_add h.price h.change).trans_eq (by ring)))

theorem at_base :
    |P.pivot δ S.e P.b - P.cutShift (P.rate S.e)| ≤ M*S.e := by
  have hh := h.ramp.change P.b h.side.b_mem
  rwa [h.rate.one_cut h.side.entry h.side.b_mem,h.side.vanish,zero_add] at hh

end Reading

end Graded
end ReturnLaws
