module

public import Statement
public import Proofs.ComplexTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Taylor estimates that retain the damping from the real part -/

open Complex

theorem exp_difference {r : ℝ} {z w : ℂ} (hz : z.re ≤ r) (hw : w.re ≤ r) :
    ‖exp z - exp w‖ ≤ ‖z-w‖ * Real.exp r := by
  rw [mul_comm]
  exact (convex_halfSpace_re_le r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := exp) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by rw [norm_exp]; exact Real.exp_le_exp.mpr hx) hw hz

theorem exp_error {r : ℝ} {z w : ℂ} (hz : z.re ≤ r) (hw : w.re ≤ r) :
    ‖exp z - exp w - (z-w)*exp w‖ ≤ ‖z-w‖^2 * Real.exp r := by
  let S := {c : ℂ | c.re ≤ r} ∩ Metric.closedBall w ‖z-w‖
  have hS : Convex ℝ S := (convex_halfSpace_re_le r).inter (convex_closedBall _ _)
  have hd (t) (_ : t ∈ S) : HasDerivWithinAt (fun c => exp c - (c-w)*exp w)
      (exp t - exp w) S t := by
    simpa using ((hasDerivAt_exp t).fun_sub
      (((hasDerivAt_id' t).sub_const w).mul_const (exp w))).hasDerivWithinAt (s := S)
  have hb (t : ℂ) (ht : t ∈ S) : ‖exp t - exp w‖ ≤ ‖z-w‖ * Real.exp r := by
    exact (exp_difference ht.1 hw).trans (mul_le_mul_of_nonneg_right
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using ht.2) (Real.exp_pos r).le)
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show w ∈ S from ⟨hw,Metric.mem_closedBall_self (norm_nonneg _)⟩)
    (show z ∈ S from ⟨hz,by simp [Metric.mem_closedBall,dist_eq_norm]⟩)
  rw [sub_self,zero_mul,sub_zero] at h
  rw [sub_right_comm, sq,mul_right_comm ‖z-w‖ ‖z-w‖]
  exact h

theorem exp_product_error {r : ℝ} {z w : ℂ} (hz : z.re ≤ r) (hw : w.re ≤ r)
    (U A V W : ℂ) :
    ‖U * exp z - (A + V + A*W) * exp w‖ ≤
      (‖U-A-V‖ + ‖U-A‖*‖z-w‖ + ‖A‖*(‖z-w‖^2 + ‖z-w-W‖)) * Real.exp r := by
  have he : U * exp z - (A + V + A*W) * exp w =
      (U-A-V)*exp w + (U-A)*(exp z-exp w) +
      A*((exp z-exp w-(z-w)*exp w)+(z-w-W)*exp w) := by ring
  rw [he,add_mul,add_mul, mul_assoc ‖A‖, add_mul, mul_assoc ‖U-A‖]
  have hb := (norm_exp w).trans_le (Real.exp_le_exp.mpr hw)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]
    gcongr
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (exp_difference hz hw) (norm_nonneg _)
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (exp_error hz hw) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))


namespace Oscillation
variable {D : Oscillation} {u v M c ν x : ℝ}

@[simp] theorem H_zero (D : Oscillation) : D.H 0 = D.b 1 0 0 := by simp [H]

def diff (D : Oscillation) (x : ℝ) := D.b 0 0 x - D.b 1 1 x

theorem Hyp.diffBound (h : D.Hyp u v M c ν) (hab : -u < v) :
    CBound 4 (-u) v (2*M) D.diff :=
  (h.direct 0 0).complex_sub (h.direct 1 1) hab

theorem Hyp.H_deriv (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) :
    deriv D.H 0 = deriv (D.b 1 0) 0 + D.b 1 0 0 * D.diff 0 := by
  have hr := Icc_mem_nhds (neg_neg_of_pos hu) hv
  have hb := ((h.direct 1 0).d1 (center hu hv)).hasDerivAt hr
  have he := (Volterra.primitive (h.diffBound (band hu hv)).1.continuousOn
    (center hu hv) (center hu hv)).hasDerivAt hr
  simpa only [intervalIntegral.integral_same,exp_zero,mul_one,one_mul,H,diff] using!
    (hb.differentiableAt.hasDerivAt.fun_mul he.cexp).deriv

def hK (M : ℝ) := M + M * (2*M)

theorem Hyp.H_deriv_bound (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) :
    ‖deriv D.H 0‖ ≤ hK M := by
  rw [h.H_deriv hu hv]
  apply (norm_add_le _ _).trans
  rw [norm_mul,((h.direct 1 0).d1 (center hu hv) |>.hasDerivAt
    (Icc_mem_nhds (neg_neg_of_pos hu) hv)).deriv]
  exact add_le_add ((h.direct 1 0).d1_le (center hu hv))
    (mul_le_mul ((h.direct 1 0).bound (center hu hv)) ((h.diffBound (band hu hv)).bound
      (center hu hv)) (norm_nonneg _) ((norm_nonneg _).trans
        ((h.direct 1 0).bound (center hu hv))))

theorem mem_abs_bound (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Icc (-u) v) :
    |x| ≤ u+v := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

def hErr (u v M : ℝ) :=
  (M + M*(2*M) + M*((2*M)^2 + 2*M)) * Real.exp (2*M*(u+v))

theorem Hyp.H_taylor (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) (hm : 0 < M)
    (hx : x ∈ Icc (-u) v) :
    ‖D.H x - D.H 0 - deriv D.H 0 * x‖ ≤ hErr u v M * |x|^2 := by
  let z := ∫ t in (0:ℝ)..x, D.diff t
  let f := D.b 1 0
  have h₀ := center hu hv
  have hd := h.diffBound (band hu hv)
  have hf := h.direct 1 0
  have h₁ : ‖f x - f 0‖ ≤ M*|x| := by
    simpa only [iteratedDerivWithin_zero] using hf.lip_j hm.le (band hu hv) h₀ hx (by decide : 0 < 4)
  have h₂ : ‖z‖ ≤ 2*M*|x| := by
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (f := D.diff)
      (fun t ht => hd.bound (uIcc_subset_Icc h₀ hx (uIoc_subset_uIcc ht)))
  have h₃ : ‖z - D.diff 0*x‖ ≤ 2*M*|x|^2 := by
    simpa using complex_linear_error (by positivity : 0 ≤ 2*M) h₀ hx
      (fun t ht => Volterra.primitive hd.1.continuousOn h₀ ht) (fun t ht => by
        simpa only [iteratedDerivWithin_zero] using
          hd.lip_j (by positivity) (band hu hv) h₀ ht (by decide : 0 < 4))
  have hz : z.re ≤ 2*M*(u+v) := (re_le_norm z).trans (h₂.trans
    (mul_le_mul_of_nonneg_left (mem_abs_bound hu hv hx) (by positivity)))
  have he := exp_product_error hz (show (0:ℂ).re ≤ 2*M*(u+v) by simp; positivity)
    (f x) (f 0) (deriv f 0 * x) (D.diff 0 * x)
  rw [exp_zero,mul_one,sub_zero] at he
  rw [H_zero,h.H_deriv hu hv]
  change ‖f x * exp z - f 0 - (deriv f 0 + f 0 * D.diff 0) * x‖ ≤ _
  rw [sub_sub,add_mul,mul_assoc,← add_assoc]
  apply he.trans
  calc
    _ ≤ (M*|x|^2 + M*|x| *(2*M*|x|) + M*((2*M*|x|)^2 + 2*M*|x|^2)) *
        Real.exp (2*M*(u+v)) := by
      have hb : ‖f x - f 0 - deriv f 0 * x‖ ≤ M*|x|^2 :=
        (hf.expansion hm.le (neg_neg_of_pos hu) hv hx).1
      have ha : ‖f 0‖ ≤ M := hf.bound h₀
      gcongr
    _ = _ := by unfold hErr; ring


def hLip (u v M : ℝ) := hErr u v M * (u+v) + hK M

theorem hK_pos (hm : 0 < M) : 0 < hK M := by unfold hK; positivity

theorem hErr_pos (u v : ℝ) (hm : 0 < M) : 0 < hErr u v M := by unfold hErr; positivity

theorem hLip_pos (hu : 0 < u) (hv : 0 < v) (hm : 0 < M) : 0 < hLip u v M :=
  add_pos (mul_pos (hErr_pos u v hm) (add_pos hu hv)) (hK_pos hm)

theorem Hyp.H_lip (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) (hm : 0 < M)
    (hx : x ∈ Icc (-u) v) :
    ‖D.H x - D.H 0‖ ≤ hLip u v M * |x| := by
  have ha := norm_add_le (D.H x - D.H 0 - deriv D.H 0 * x) (deriv D.H 0 * x)
  rw [sub_add_cancel,norm_mul,norm_real,Real.norm_eq_abs] at ha
  apply ha.trans
  rw [hLip,add_mul,mul_assoc]
  exact add_le_add ((h.H_taylor hu hv hm hx).trans
    (mul_le_mul_of_nonneg_left (by rw [sq]; gcongr; exact mem_abs_bound hu hv hx)
      (hErr_pos u v hm).le))
    (mul_le_mul_of_nonneg_right (h.H_deriv_bound hu hv) (abs_nonneg _))

end Oscillation
end ReturnLaws

