module

public import Statement
public import Proofs.NearDefect
public import Proofs.NearLeading

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Terminal component after removing the signed direct path -/

open FiniteOrder
namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}
namespace Sample
variable (h : Sample D u v M c ν e y)
include h

theorem initial_discount :
    discount (D.gap 1) e v (-u) * D.size u e y (-u) ≤
      endK c / u * waveK u v M * Real.sqrt e := by
  have h₀ := h.neg_weight.last
  rw [zero_sub,neg_neg] at h₀
  rw [mul_right_comm (endK _ / u)]
  refine mul_le_mul ?_ (h.bound h.ha) (D.size_pos _ _ _ _) ((discount_pos _ _ _ _).le.trans h₀)
  rw [← discount_chain (h.coeff.c_gap 1) e h.hb h.hz h.ha]
  exact (mul_le_of_le_one_left (discount_pos _ _ _ _).le
    (discount_le_one h.r.pos h.hv.le (fun z _ => D.gap_nonneg _ z))).trans h₀

theorem conv_size :
    D.convolution e 1 v (-u) (D.size u e y) ≤
      (waveK u v M * endK c + totalK u v M c) * Real.sqrt e := by
  have cf := h.coeff.c_size h.r.pos y
  apply (h.coeff.conv_split h.r.pos 1 h.ha h.hz h.hb cf (fun _ _ => D.size_pos _ _ _ _)).trans
  rw [add_mul,mul_assoc]
  apply add_le_add _ h.right_total
  exact (h.coeff.conv_le_const e 1 h.ha h.hz h.hz.1 cf (fun _ hx => h.bound (h.left hx))).trans
    (mul_le_mul_of_nonneg_left (h.neg_weight.left 0 (right_mem_Icc.mpr h.hz.1))
      (waveK_pos _ _ _).le)

def sourceK (u v M c : ℝ) :=
  duhamelK u v M c * (terminalK u v M c + endK c / u * waveK u v M +
    (waveK u v M * endK c + totalK u v M c))

theorem all_duhamel :
    ‖D.wave u e y 1 v - ∫ x in (-u)..v, D.feed e 1 v (D.wave u e y 0) x‖ ≤
      sourceK u v M c * Real.sqrt e ^ 3 := by
  have hd := h.coeff.duhamel h.hm h.hc h.r.pos y 1 h.ha h.hb h.ha.2
  rw [h.init1,mul_zero,sub_zero,other_one] at hd
  apply hd.trans
  have h₀ := add_le_add (add_le_add h.terminal h.initial_discount) h.conv_size
  rw [← add_mul,← add_mul] at h₀
  apply (mul_le_mul_of_nonneg_left h₀ (mul_pos h.r.pos (duhamelK_pos _ _ h.hm h.hc)).le).trans
  rw [sourceK,pow_succ,Real.sq_sqrt h.r.pos.le]
  exact le_of_eq (by ring)


def remainderK (u v M c : ℝ) := |sourceK u v M c| + kernelK u v M*M*defectK u v M c

theorem direct_error :
    ‖D.wave u e y 1 v - D.Z u v e * (∫ t in (-u)..v, D.pathFn e t) * y‖ ≤
      remainderK u v M c * Real.sqrt e ^ 3 * logScale e := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (∫ x in (-u)..v, D.feed e 1 v (D.wave u e y 0) x) _).trans
  rw [h.coeff.path_sub h.hu h.hv h.hc h.r.pos,remainderK,add_mul,add_mul]
  apply add_le_add
  · exact h.all_duhamel.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) h.r.log))
  · rw [mul_assoc (_ * M),mul_assoc (_ * M),mul_assoc (defectK _ _ _ _)]
    exact (h.coeff.feed_integral h.hm e 1 h.ha h.hb h.ha.2
      (h.coeff.c_defect h.r.pos y)).trans
      (mul_le_mul_of_nonneg_left h.defect_bound (mul_pos (kernelK_pos _ _ _) h.hm).le)

def nearK (u v M c : ℝ) := |transferK u v M c (remainderK u v M c)| + 1

omit h in
theorem nearK_pos (u v M c : ℝ) : 0 < nearK u v M c := by unfold nearK; positivity

theorem near_error :
    ‖(D.Z u v e)⁻¹ * D.V₂₁ u v e y - D.nearValue (Real.sqrt e) (ν / Real.sqrt e) * y‖ ≤
      nearK u v M c * Real.sqrt e ^ 3 * logScale e := by
  apply (h.coeff.transfer h.hu h.hv h.hm h.hc h.r.pos h.hy h.r.small h.r.log
    h.direct_error).trans
  have hp := h.r.log_pos
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hp.le
  exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

end Sample
end Oscillation
end ReturnLaws
