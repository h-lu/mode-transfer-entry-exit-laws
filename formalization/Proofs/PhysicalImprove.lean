module

public import Statement
public import Proofs.PhysicalShorten

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The gain of one power per shortening and an initial polynomial estimate -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def sectionCost (g : ℕ) (C : ℝ) (ws : List (Window g)) := 1 + ‖array g‖^2 * productCap C ws

theorem sectionCost_large (hc : 1 ≤ C) (ws : List (Window g)) : 1 ≤ sectionCost g C ws :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (zero_le_one.trans (productCap_large hc ws)))

theorem direction_pos (hc : 1 ≤ C) : 0 < directionCost C := by
  have := zero_lt_one.trans_le hc
  unfold directionCost
  positivity

theorem Transit.start_bound (H : G.Transit k J ws a b u v C S) :
    ‖G.groupFlow J S v u‖ ≤ sectionCost g C ws * S.α^(k-1) * (S.e^(k+k))⁻¹ := by
  have hs := H.tiny
  have ha := H.pairs _ (left_mem_Icc.mpr H.ordered.le) _ (right_mem_Icc.mpr H.ordered.le)
  have hc := productCap_large H.large ws
  have hK := zero_lt_one.trans_le (sectionCost_large H.large ws)
  have he : S.e^k ≤ S.α^(k-1) :=
    (pow_le_pow_left₀ hs.eps.le hs.e_alpha k).trans
      (pow_le_pow_of_le_one hs.pos.le hs.alpha (Nat.sub_le _ _))
  have hw : windowCost k S ≤ S.α^(k-1) * (S.e^(k+k))⁻¹ := by
    refine (hs.window_rough H.short.order).trans ?_
    rw [pow_add,mul_inv,← mul_assoc]
    exact le_mul_of_one_le_left (inv_pos.mpr (pow_pos hs.eps _)).le
      (by rw [← div_eq_mul_inv]; exact (one_le_div (pow_pos hs.eps k)).mpr he)
  rw [mul_assoc]
  exact ha.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hw
    (zero_le_one.trans (hs.window_large _)) hK.le)

theorem Transit.improve (H : G.Transit k J ws a b u v C S)
    (hs : G.Sides k J a b h u v C S.e) {d : ℕ}
    (hM : ∀ s t, G.Ends a b (h/2) s t →
      ‖G.groupFlow J S t s‖ ≤ M * S.α^(k-1) * (S.e^(d+1))⁻¹) :
    ‖G.groupFlow J S v u‖ ≤
      ((1+C)*directionCost C*M + productCap C ws * (C*C)) * S.α^(k-1) * (S.e^d)⁻¹ := by
  have he := H.tiny.eps
  have ha := H.tiny.pos
  have ht := hs.loss hM
  have hC := zero_lt_one.trans_le H.large
  have hc := zero_lt_one.trans_le (productCap_large H.large ws)
  have hm : ‖mat (G.groupFlow J S v u) G.hi G.lo • G.groupLine u v‖ ≤
      productCap C ws * (C*C) * S.α^(k-1) * (S.e^d)⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul H.entry_size hs.line_size (norm_nonneg _) (by positivity)).trans ?_
    rw [show productCap C ws * S.α^(k-1) * (C*C) =
      productCap C ws * (C*C) * S.α^(k-1) by ring]
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_inv₀ (pow_pos he _)).mpr (H.tiny.e_pow _))
  refine ((norm_le_norm_sub_add _ _).trans (add_le_add ht hm)).trans_eq ?_
  rw [pow_succ,mul_inv]
  have hd := pow_pos he d
  field_simp

end Graded
end ReturnLaws
