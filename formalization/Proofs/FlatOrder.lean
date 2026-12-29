module

public import Statement
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Flat functions on the right and polynomial multipliers -/

set_option synthInstance.maxHeartbeats 180000

open Asymptotics
namespace Flat
variable {E G : Type} [Norm E] [Norm G] {f : ℝ → E} {g : ℝ → G}
    {C p L ξ : ℝ}

theorem powers (h : Flat f) (p : ℝ) :
    Small fun e => ‖f e‖ ≤ e^p := by
  obtain ⟨j,hj⟩ := exists_nat_gt p
  obtain ⟨A,hA⟩ := (h (j+1)).bound
  filter_upwards [hA,ScaleLimit.mul_small A one_pos,Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)]
    with e he hs ht
  have hp := ht.1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ e^(j+1)),pow_succ',← mul_assoc] at he
  apply (he.trans (mul_le_of_le_one_left (by positivity) hs.le)).trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hp ht.2.le hj.le

theorem transfer (h : Flat f) (hc : 0 ≤ C) (hξ : 0 < ξ)
    (hg : Small fun e => ‖g e‖ ≤ C*e^p*‖f e‖ + L*Real.exp (-ξ/e)) :
    Flat g := by
  intro j
  apply IsBigO.of_bound (C+1)
  filter_upwards [hg,h.powers ((j:ℝ)-p),ScaleLimit.exponential hξ L j,ScaleLimit.pos]
    with e he hf hs hp
  have hv := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ C*e^p)
  rw [mul_assoc C _ (e^((j:ℝ)-p)),← Real.rpow_add hp,show p+((j:ℝ)-p) = j by ring,Real.rpow_natCast] at hv
  rw [Real.rpow_natCast] at hs
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ e^j)]
  exact (he.trans (add_le_add hv hs.le)).trans_eq (by ring)

theorem comparison (h : Flat f) (hc : 0 ≤ C) (hg : Small fun e => ‖g e‖ ≤ C*‖f e‖) :
    Flat g := by
  apply h.transfer (g := g) (p := 0) (L := 0) hc one_pos
  simpa only [Real.rpow_zero,mul_one,zero_mul,add_zero] using hg

theorem mul_of_bound {u v : ℝ → ℝ} (hv : Flat v)
    (hc : 0 ≤ C) (hu : Small fun e => |u e| ≤ C*e^p) :
    Flat fun e => u e * v e := by
  apply hv.transfer (p := p) (L := 0) hc one_pos
  filter_upwards [hu] with e he
  rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

theorem mul_const {v : ℝ → ℝ} (hv : Flat v) (a : ℝ) : Flat fun e => a*v e := by
  apply hv.comparison (abs_nonneg a)
  exact Eventually.of_forall (fun e => by simp only [Real.norm_eq_abs,abs_mul,le_refl])

end Flat
end ReturnLaws
