module

public import Statement
public import Proofs.PhysicalDuhamel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Absorbing the reduction residual on all subintervals at once -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

theorem Tiny.cost_first (hs : Tiny S) (hk : 1 ≤ k) (hj : 3*k+1 ≤ J) :
    windowCost k S * S.e^J ≤ S.e := by
  have he := hs.eps
  have hp := pow_le_pow_of_le_one he.le hs.e_one (show k+1 ≤ J by omega)
  apply (mul_le_mul (hs.window_rough hk) hp (pow_pos he _).le (inv_pos.mpr (pow_pos he _)).le).trans_eq
  rw [pow_succ,inv_mul_cancel_left₀ (pow_pos he k).ne']

theorem Tiny.cost_second (hs : Tiny S) (hk : 1 ≤ k) (hj : 3*k+1 ≤ J) :
    windowCost k S ^ 2 * S.e^J ≤ S.e^(k+1) := by
  have he := hs.eps
  have hp := pow_le_pow_of_le_one he.le hs.e_one (show (k*2)+(k+1) ≤ J by omega)
  have hw := pow_le_pow_left₀ (zero_le_one.trans (hs.window_large k)) (hs.window_rough hk) 2
  apply (mul_le_mul hw hp (pow_pos he _).le (sq_nonneg _)).trans_eq
  rw [pow_add,inv_pow,← pow_mul,inv_mul_cancel_left₀ (pow_pos he (k*2)).ne']

def truncCost (D C a b : ℝ) := 2*D^2*(b-a)*C

theorem OrderData.perturb {T : Op n}
    (H : G.OrderData J a b S.e C) (hs : G.Short k a b) (hu : Icc u v ⊆ Icc a b)
    (hj : 3*k+1 ≤ J) (hD : 0 < D)
    (hb : G.MapControl k J ws S u v D (G.blockFlow J S.e) T)
    (hsmall : D*C*(b-a)*S.e ≤ 1/2) :
    OnPairs u v fun s t => ‖G.movedFlow J S.e t s - G.blockFlow J S.e t s‖ ≤
      truncCost D C a b * S.e^(k+1) := by
  have h := H.comparison hs hu hD hb
  have hL := sub_pos.mpr (hs.center.1.trans hs.center.2)
  have hC := H.cost
  have hn : D*windowCost k S * (C*S.e^J) * (b-a) ≤ 1/2 := by
    refine le_trans ?_ hsmall
    convert mul_le_mul_of_nonneg_left (hb.tiny.cost_first hs.order hj)
      (by positivity : 0 ≤ D*C*(b-a)) using 1
    ring
  intro s h₁ t h₂
  have hh := h.difference h₁ h₂ hn
  rw [mul_one,mul_one] at hh
  refine hh.trans ?_
  unfold truncCost
  convert mul_le_mul_of_nonneg_left (hb.tiny.cost_second hs.order hj)
    (by positivity : 0 ≤ 2*D^2*(b-a)*C) using 1
  ring

theorem OrderData.absorb {T : Op n}
    (H : G.OrderData J a b S.e C) (hs : G.Short k a b) (hu : Icc u v ⊆ Icc a b)
    (ht : u ≤ v) (hj : 3*k+1 ≤ J) (hD : 0 < D)
    (hb : G.MapControl k J ws S u v D (G.blockFlow J S.e) T)
    (hsmall : D*C*(b-a)*S.e ≤ 1/2) :
    G.MapControl k J ws S u v (truncCost D C a b + truncCost D C a b + D)
      (G.movedFlow J S.e) T := by
  have hL := sub_pos.mpr (hs.center.1.trans hs.center.2)
  have hC := H.cost
  have hk : 0 ≤ truncCost D C a b := by unfold truncCost; positivity
  have he := H.perturb hs hu hj hD hb hsmall
  apply hb.add_error hk hk
  · exact fun s h₁ t h₂ => (he s h₁ t h₂).trans (mul_le_of_le_one_right hk (hb.tiny.e_pow _))
  rw [mul_assoc]
  exact (he u (left_mem_Icc.mpr ht) v (right_mem_Icc.mpr ht)).trans
    (mul_le_mul_of_nonneg_left (hb.tiny.power_error k) hk)

end Graded
end ReturnLaws
