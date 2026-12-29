module

public import Statement
public import Proofs.NearCrossing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Error in using the uncoupled input plane -/

open FiniteOrder
namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}
namespace Sample
variable (h : Sample D u v M c ν e y)
include h

def leftErrK (u v M c : ℝ) :=
  variationK u v M c + kernelK u v M*M*(areaK (-u) v c * rawK u v M)

theorem leftErrK_pos : 0 < leftErrK u v M c :=
  add_pos (variationK_pos h.hu h.hv h.hm h.hc)
    (mul_pos (mul_pos (kernelK_pos _ _ _) h.hm)
      (mul_pos (areaK_pos h.ha.2 h.hc) (rawK_pos _ _ h.hm)))

theorem left_error (hx : x ∈ Icc (-u) 0) :
    ‖D.defect u e y x‖ ≤ leftErrK u v M c * (e * logScale e) := by
  have hi := h.coeff.increment_mass h.hm h.hc h.r.pos h.hy 0 h.ha (h.left hx) hx.1
  rw [h.init0,other_zero] at hi
  rw [leftErrK,add_mul,mul_assoc (_ * M)]
  apply hi.trans
  apply add_le_add
  · rw [mul_comm e (variationK _ _ _ _)]
    exact mul_le_mul_of_nonneg_left h.r.le_log (variationK_pos h.hu h.hv h.hm h.hc).le
  · apply mul_le_mul_of_nonneg_left _ (mul_pos (kernelK_pos _ _ _) h.hm).le
    exact (integral_subinterval (h.coeff.c_wave h.r.pos y 1).norm (fun _ _ => norm_nonneg _)
      le_rfl le_rfl hx.1 hx.2 h.hv.le).trans h.left_mass

theorem step_error (hx : x ∈ Icc 0 v) :
    ‖D.defect u e y x‖ ≤
      ‖D.wave u e y 0 x - D.kernel e 0 x 0 * D.wave u e y 0 0‖ +
      kernelK u v M * discount (D.gap 0) e x 0 * (leftErrK u v M c * (e * logScale e)) := by
  have he : D.defect u e y x = (D.wave u e y 0 x - D.kernel e 0 x 0 * D.wave u e y 0 0)
      + D.kernel e 0 x 0 * D.defect u e y 0 := by
    rw [defect,defect,incident,incident,← h.coeff.kernel_chain e 0 (h.right hx) h.hz h.ha]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_mul (h.coeff.kernel_le h.hm e 0 (h.right hx) h.hz)
    (h.left_error (right_mem_Icc.mpr h.hz.1)) (norm_nonneg _)
    (mul_pos (kernelK_pos _ _ _) (discount_pos _ _ _ _)).le)


theorem right_increment (hx : x ∈ Icc 0 v) :
    ‖D.wave u e y 0 x - D.kernel e 0 x 0 * D.wave u e y 0 0‖ ≤
      e * duhamelK u v M c *
        ((discount (D.gap 0) e x 0 * incomingK u v M + tailK u v M c * Real.sqrt e) +
          discount (D.gap 0) e x 0 * waveK u v M + waveK u v M * (endK c * Real.sqrt e)) +
      (kernelK u v M*M) * (rightOneK u v M c * Real.sqrt e * fromLeft (D.gap 0) e 0 x) := by
  apply (h.coeff.increment h.hm h.hc h.r.pos y 0 h.hz (h.right hx) hx.1).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (mul_pos h.r.pos (duhamelK_pos _ _ h.hm h.hc)).le
    refine add_le_add (add_le_add (h.right_size hx) (mul_le_mul_of_nonneg_left
      (h.bound h.hz) (discount_pos _ _ _ _).le)) ?_
    exact (h.coeff.conv_le_const e 0 h.hz (h.right hx) hx.1 (h.coeff.c_size h.r.pos y)
      (fun _ hz => h.bound (Icc_subset_Icc h.hz.1 hx.2 hz))).trans
      (mul_le_mul_of_nonneg_left (h.pos_weight.left x hx) (waveK_pos _ _ _).le)
  · apply mul_le_mul_of_nonneg_left _ (mul_pos (kernelK_pos _ _ _) h.hm).le
    exact h.coeff.conv_le_const e 0 h.hz (h.right hx) hx.1
      (h.coeff.c_wave h.r.pos y 1).norm (fun _ hz => h.right_one ⟨hz.1,hz.2.trans hx.2⟩)


def inheritedK (u v M c : ℝ) :=
  duhamelK u v M c * (incomingK u v M + waveK u v M) + kernelK u v M * leftErrK u v M c
def smallK (u v M c : ℝ) :=
  duhamelK u v M c * (tailK u v M c + waveK u v M * endK c)
def returnedK (u v M c : ℝ) := kernelK u v M*M*rightOneK u v M c

theorem inheritedK_pos : 0 < inheritedK u v M c :=
  add_pos (mul_pos (duhamelK_pos _ _ h.hm h.hc)
    (add_pos (incomingK_pos _ _ _) (waveK_pos _ _ _)))
    (mul_pos (kernelK_pos _ _ _) h.leftErrK_pos)
theorem returnedK_pos : 0 < returnedK u v M c :=
  mul_pos (mul_pos (kernelK_pos _ _ _) h.hm) h.rightOneK_pos

theorem right_error (hx : x ∈ Icc 0 v) :
    ‖D.defect u e y x‖ - smallK u v M c * (e * Real.sqrt e) ≤
      discount (D.gap 0) e x 0 * (inheritedK u v M c * (e * logScale e)) +
        fromLeft (D.gap 0) e 0 x * (returnedK u v M c * Real.sqrt e) := by
  let d := discount (D.gap 0) e x 0
  have h₁ := (h.step_error hx).trans (add_le_add (h.right_increment hx) le_rfl)
  have hp : 0 ≤ duhamelK u v M c * d * (incomingK u v M + waveK u v M) :=
    (mul_pos (mul_pos (duhamelK_pos u v h.hm h.hc) (discount_pos _ _ _ _))
      (add_pos (incomingK_pos _ _ _) (waveK_pos _ _ _))).le
  have h₂ := mul_le_mul_of_nonneg_left h.r.le_log hp
  unfold inheritedK returnedK smallK
  unfold d at h₂
  linarith only [h₁,h₂]

def rightErrK (u v M c : ℝ) := endK c * inheritedK u v M c +
  areaK (-u) v c * returnedK u v M c + v * smallK u v M c

theorem right_error_mass :
    (∫ x in (0:ℝ)..v, ‖D.defect u e y x‖) ≤ rightErrK u v M c * (Real.sqrt e ^ 3 * logScale e) := by
  have c₀ := (h.coeff.c_defect h.r.pos y).norm
  have c₁ := c₀.fun_sub (continuousOn_const (c := smallK u v M c * (e * Real.sqrt e)))
  have hh := integrated_bridge ((h.coeff.c_gap 0).mono h.right) (c₁.mono h.right) e h.hv.le
    (fun _ hx => h.right_error hx)
  rw [intervalIntegral.integral_sub (cII c₀ h.hz h.hb) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  have hsmall : 0 < smallK u v M c := mul_pos (duhamelK_pos _ _ h.hm h.hc)
    (add_pos h.tailK_pos (mul_pos (waveK_pos _ _ _) (endK_pos h.hc)))
  have h₁ := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right h.pos_weight.right
      (mul_pos h.inheritedK_pos (mul_pos h.r.pos h.r.log_pos)).le)
    (mul_le_mul_of_nonneg_right h.pos_weight.triangle
      (mul_pos h.returnedK_pos h.r.root).le))
  have h₂ := mul_le_mul_of_nonneg_left h.r.log
    (mul_pos h.hv (mul_pos hsmall (mul_pos h.r.pos h.r.root))).le
  rw [pow_succ,Real.sq_sqrt h.r.pos.le,rightErrK]
  linarith only [h₁,h₂]


def defectK (u v M c : ℝ) := leftErrK u v M c * endK c + rightErrK u v M c

theorem defect_bound :
    D.convolution e 1 v (-u) (fun x => ‖D.defect u e y x‖) ≤
      defectK u v M c * (Real.sqrt e ^ 3 * logScale e) := by
  have cf := (h.coeff.c_defect h.r.pos y).norm
  apply (h.coeff.conv_split h.r.pos 1 h.ha h.hz h.hb cf (fun x _ => norm_nonneg _)).trans
  rw [defectK,add_mul]
  apply add_le_add _ h.right_error_mass
  apply (h.coeff.conv_le_const e 1 h.ha h.hz h.hz.1 cf (fun _ hx => h.left_error hx)).trans
  apply (mul_le_mul_of_nonneg_left (h.neg_weight.left 0 (right_mem_Icc.mpr h.hz.1))
    (mul_pos h.leftErrK_pos (mul_pos h.r.pos h.r.log_pos)).le).trans
  rw [pow_succ,Real.sq_sqrt h.r.pos.le]
  exact le_of_eq (by ring)

end Sample
end Oscillation
end ReturnLaws
