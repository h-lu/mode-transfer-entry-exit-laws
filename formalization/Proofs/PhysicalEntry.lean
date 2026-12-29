module

public import Statement
public import Proofs.PhysicalTransit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Physical section entry with an absolute error uniform at cancellation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window
namespace Transit
variable (H : G.Transit k J ws a b u v C S)
include H

theorem exact_entry :
    mat (G.groupFlow J S v u) G.hi G.lo = S.α^(k-1) *
      mat (flow (G.F J S S.e) S.η (S.t G.c v) (S.t G.c u)) G.hi G.lo := by
  rw [G.dilation_flow H.tiny.eps H.tiny.pos H.star H.cont (left_mem_Icc.mpr H.ordered.le)
    (right_mem_Icc.mpr H.ordered.le),H.short.extreme_entry H.tiny.pos]

theorem entry_size :
    |mat (G.groupFlow J S v u) G.hi G.lo| ≤ productCap C ws * S.α^(k-1) := by
  rw [H.exact_entry,abs_mul,abs_of_pos (pow_pos H.tiny.pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((entry_norm _ _ _).trans (H.cap.full H.route.order.1.le))
    (pow_pos H.tiny.pos _).le

theorem entry_error (hp : G.Pieces J S ws u v p) :
    |mat (G.groupFlow J S v u) G.hi G.lo - S.α^(k-1) *
      (G.multiplier J S ws u v p * Window.oscillation (G.F J S S.e) S.η ws)| ≤
      errorCap C ws * S.α^(k-1) * S.η := by
  have hd := H.route.absolute hp.1 H.cont G.dim_pos H.tiny.eta_pos H.tiny.fast H.large
  have hh := (entry_norm _ G.hi G.lo).trans hd
  rw [mat_sub,Matrix.sub_apply,mat_smul,Matrix.smul_apply,smul_eq_mul,mat_entry
    (compose _ _ _ _ _ _),mul_comm (Window.oscillation _ _ _)] at hh
  rw [H.exact_entry,← mul_sub,abs_mul,abs_of_pos (pow_pos H.tiny.pos _)]
  exact (mul_le_mul_of_nonneg_left hh (pow_pos H.tiny.pos (k-1)).le).trans_eq (by ring)

end Transit

end Graded
end ReturnLaws
