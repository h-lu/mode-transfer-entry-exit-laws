module

public import Statement
public import Proofs.NearWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Transport across a simple meeting of the two real parts -/

namespace Oscillation

/-- Data for one evaluation of the uniform bound. -/
structure Sample (D : Oscillation) (u v M c ν e : ℝ) (y : ℂ) : Prop where
  hu : 0 < u
  hv : 0 < v
  hm : 0 < M
  hc : 0 < c
  r : RootRegime e
  hy : ‖y‖ = 1
  coeff : D.Hyp u v M c ν

end Oscillation

open FiniteOrder
namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}
namespace Sample
variable (h : Sample D u v M c ν e y)
include h

theorem ha : -u ∈ Icc (-u) v := left_mem_Icc.mpr (band h.hu h.hv).le
theorem hb : v ∈ Icc (-u) v := right_mem_Icc.mpr (band h.hu h.hv).le
theorem hz : (0:ℝ) ∈ Icc (-u) v := center h.hu h.hv

theorem left : Icc (-u) 0 ⊆ Icc (-u) v := Icc_subset_Icc le_rfl h.hv.le
theorem right : Icc 0 v ⊆ Icc (-u) v := Icc_subset_Icc h.hz.1 le_rfl

theorem neg_weight : LossBounds (D.gap 1) (-u) 0 e c (areaK (-u) v c) :=
  h.coeff.negative_weight h.hu h.hv h.hc h.r

theorem pos_weight : LossBounds (D.gap 0) 0 v e c (areaK (-u) v c) :=
  h.coeff.positive_weight h.hu h.hv h.hc h.r

theorem init0 : D.wave u e y 0 (-u) = y := by
  rw [h.coeff.initial h.hu h.hv, pair_fst]

theorem init1 : D.wave u e y 1 (-u) = 0 := by
  rw [h.coeff.initial h.hu h.hv, pair_snd]

theorem bound (hx : x ∈ Icc (-u) v) : D.size u e y x ≤ waveK u v M :=
  h.coeff.size_le h.hm h.r.pos h.hy hx

theorem left_point (hx : x ∈ Icc (-u) 0) :
    ‖D.wave u e y 1 x‖ ≤ fromLeft (D.gap 1) e (-u) x * rawK u v M := by
  have hb := h.coeff.raw h.hm h.r.pos h.hy 1 h.ha (h.left hx) hx.1
  rwa [h.init1,mul_zero,sub_zero,mul_comm (rawK _ _ _),← fromLeft] at hb

theorem left_mass :
    (∫ x in (-u)..0, ‖D.wave u e y 1 x‖) ≤
      (areaK (-u) v c * rawK u v M) * (e * logScale e) := by
  have cg := (h.coeff.c_gap 1).mono h.left
  rw [mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.neg_weight.triangle (rawK_pos _ _ h.hm).le)
  rw [area_left cg e h.hz.1,← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on h.hz.1
    (cII (h.coeff.c_wave h.r.pos y 1).norm h.ha h.hz)
    (((fromLeft_cont cg e h.hz.1).intervalIntegrable_of_Icc h.hz.1).mul_const _)
    (fun _ hx => h.left_point hx)


def incomingK (u v M : ℝ) := kernelK u v M * waveK u v M

omit h in
theorem incomingK_pos (u v M : ℝ) : 0 < incomingK u v M :=
  mul_pos (kernelK_pos _ _ _) (waveK_pos _ _ _)

theorem right_point (hx : x ∈ Icc 0 v) :
    ‖D.wave u e y 0 x‖ ≤ discount (D.gap 0) e x 0 * incomingK u v M +
      fromLeft (D.gap 0) e 0 x * rawK u v M := by
  have hb := h.coeff.raw h.hm h.r.pos h.hy 0 h.hz (h.right hx) hx.1
  rw [mul_comm (rawK _ _ _),← fromLeft] at hb
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm]
  apply add_le_add _ hb
  rw [norm_mul,incomingK,← mul_assoc,mul_comm _ (kernelK _ _ _)]
  exact mul_le_mul (h.coeff.kernel_le h.hm _ _ (h.right hx) h.hz)
    ((D.wave_size _ _ _ _ _).trans (h.bound h.hz)) (norm_nonneg _)
    (mul_nonneg (kernelK_pos _ _ _).le (discount_pos _ _ _ _).le)

def rightMassK (u v M c : ℝ) :=
  endK c * incomingK u v M + areaK (-u) v c * rawK u v M

theorem rightMassK_pos : 0 < rightMassK u v M c :=
  add_pos (mul_pos (endK_pos h.hc) (incomingK_pos _ _ _))
    (mul_pos (areaK_pos h.ha.2 h.hc) (rawK_pos _ _ h.hm))

theorem right_mass :
    (∫ x in (0:ℝ)..v, ‖D.wave u e y 0 x‖) ≤ rightMassK u v M c * Real.sqrt e := by
  apply (integrated_bridge ((h.coeff.c_gap 0).mono h.right)
    ((h.coeff.c_wave h.r.pos y 0).norm.mono h.right) e h.hv.le
    (fun _ hx => h.right_point hx)).trans
  rw [rightMassK,add_mul,mul_right_comm (endK _),mul_right_comm (areaK _ _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right h.pos_weight.right (incomingK_pos _ _ _).le)
    (mul_le_mul_of_nonneg_right (h.pos_weight.triangle.trans
      (mul_le_mul_of_nonneg_left h.r.log_root (areaK_pos h.ha.2 h.hc).le)) (rawK_pos _ _ h.hm).le)

def rightOneK (u v M c : ℝ) :=
  variationK u v M c + (kernelK u v M*M) * rightMassK u v M c +
    kernelK u v M * (endK c * rawK u v M)

theorem rightOneK_pos : 0 < rightOneK u v M c :=
  add_pos (add_pos (variationK_pos h.hu h.hv h.hm h.hc)
    (mul_pos (mul_pos (kernelK_pos _ _ _) h.hm) h.rightMassK_pos))
    (mul_pos (kernelK_pos _ _ _) (mul_pos (endK_pos h.hc) (rawK_pos _ _ h.hm)))

theorem right_one (hx : x ∈ Icc 0 v) :
    ‖D.wave u e y 1 x‖ ≤ rightOneK u v M c * Real.sqrt e := by
  have hb := h.coeff.increment_mass h.hm h.hc h.r.pos h.hy 1 h.hz (h.right hx) hx.1
  rw [other_one] at hb
  have hp := variationK_pos h.hu h.hv h.hm h.hc
  have hk := kernelK_pos u v M
  have hm := h.hm
  apply (norm_le_norm_sub_add _ _).trans
  rw [rightOneK,add_mul,add_mul,mul_comm (variationK _ _ _ _),mul_assoc (_ * M),
    mul_assoc (kernelK _ _ _) (endK _ * _),mul_right_comm (endK _)]
  refine add_le_add (hb.trans (add_le_add (mul_le_mul_of_nonneg_right h.r.le_root hp.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))) ?_
  · apply le_trans _ h.right_mass
    apply integral_subinterval (h.coeff.c_wave h.r.pos y 0).norm
      (fun _ _ => norm_nonneg _) h.hz.1 le_rfl hx.1 hx.2 le_rfl
  · rw [norm_mul]
    exact mul_le_mul (h.coeff.kernel_bound h.hm h.r.pos _ h.hz (h.right hx) hx.1)
      ((h.left_point (right_mem_Icc.mpr h.hz.1)).trans
        (mul_le_mul_of_nonneg_right (h.neg_weight.left _ (right_mem_Icc.mpr h.hz.1))
          (rawK_pos _ _ h.hm).le)) (norm_nonneg _) hk.le


def tailK (u v M c : ℝ) := endK c * rawK u v M + rightOneK u v M c

theorem tailK_pos : 0 < tailK u v M c :=
  add_pos (mul_pos (endK_pos h.hc) (rawK_pos _ _ h.hm)) h.rightOneK_pos

theorem right_size (hx : x ∈ Icc 0 v) :
    D.size u e y x ≤ discount (D.gap 0) e x 0 * incomingK u v M +
      tailK u v M c * Real.sqrt e := by
  rw [tailK,add_mul,← add_assoc,mul_right_comm (endK _)]
  refine add_le_add ((h.right_point hx).trans (add_le_add le_rfl ?_)) (h.right_one hx)
  exact mul_le_mul_of_nonneg_right (h.pos_weight.left x hx) (rawK_pos _ _ h.hm).le

def totalK (u v M c : ℝ) := rightMassK u v M c + v * rightOneK u v M c

theorem right_total :
    (∫ x in (0:ℝ)..v, D.size u e y x) ≤ totalK u v M c * Real.sqrt e := by
  have cw := h.coeff.c_wave h.r.pos y
  rw [totalK,add_mul,mul_assoc v]
  unfold size
  rw [intervalIntegral.integral_add (cII (cw 0).norm h.hz h.hb)
    (cII (cw 1).norm h.hz h.hb)]
  apply add_le_add h.right_mass
  simpa only [sub_zero] using integral_upper_const h.hv.le ((cw 1).norm.mono h.right)
    (fun _ hx => h.right_one hx)

def terminalK (u v M c : ℝ) := endK c / v * incomingK u v M + tailK u v M c

theorem terminal :
    D.size u e y v ≤ terminalK u v M c * Real.sqrt e := by
  have hd := h.pos_weight.last
  rw [sub_zero] at hd
  rw [terminalK,add_mul,mul_right_comm (endK _ / v)]
  apply (h.right_size (right_mem_Icc.mpr h.hv.le)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right hd (incomingK_pos _ _ _).le) le_rfl

end Sample
end Oscillation
end ReturnLaws
