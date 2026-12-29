module

public import Statement
public import Proofs.TurningAction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An integrable bound for the first variation across both moving turns -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

theorem inverse_root_integrable (l a b : ℝ) :
    IntervalIntegrable (fun t => (Real.sqrt |t-l|)⁻¹) volume a b := by
  have hi := (intervalIntegral.intervalIntegrable_cpow' (a := a-l) (b := b-l)
    (r := ((-(1/2):ℝ) : ℂ)) (by norm_num)).norm.comp_sub_right l
  simpa only [sub_add_cancel,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,
    Real.rpow_neg (abs_nonneg _),Real.sqrt_eq_rpow] using hi

namespace Profile
variable (h : Profile Q p a b)
include h

theorem inverse_bound :
    ∃ g, IntervalIntegrable g volume a b ∧ ∀ t ∈ Icc a b, Q p t ≠ 0 →
      (Real.sqrt |Q p t|)⁻¹ ≤ g t := by
  let X := fun t => Real.sqrt |t-h.L p|
  let Y := fun t => Real.sqrt |t-h.R p|
  let Z := fun t => Real.sqrt (h.factor p t)
  have hZ : ContinuousOn Z (Icc a b) := ContinuousOn.sqrt fun t ht =>
    ((h.cd ht).continuousAt.comp (f := fun u => (p,u)) (x := t) (by fun_prop)).continuousWithinAt
  have hc : ContinuousOn (fun t => (X t+Y t)*Z t) (Icc a b) :=
    ContinuousOn.mul (by unfold X Y; fun_prop) hZ
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.span.le) hc
  let D := (X s+Y s)*Z s
  have hd : 0 < D := by
    apply mul_pos _ (Real.sqrt_pos.mpr (h.positive hs))
    by_cases he : s = h.L p
    · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr
        (abs_pos.mpr (sub_ne_zero.mpr (he.trans_ne h.gap.ne))))
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr he)))
      (Real.sqrt_nonneg _)
  refine ⟨fun t => D⁻¹ * ((X t)⁻¹+(Y t)⁻¹),((inverse_root_integrable (h.L p) a b).add
    (inverse_root_integrable (h.R p) a b)).const_mul _,fun t ht hn => ?_⟩
  have he := h.equation.self_of_nhds t
  rw [he] at hn
  have hx : 0 < X t := Real.sqrt_pos.mpr
    (abs_pos.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  have hy : 0 < Y t := Real.sqrt_pos.mpr
    (abs_pos.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  have hz : 0 < Z t := Real.sqrt_pos.mpr (h.positive ht)
  rw [he,abs_mul,abs_of_pos (h.positive ht),Real.sqrt_mul (abs_nonneg _),abs_mul,
    Real.sqrt_mul (abs_nonneg _)]
  change (X t*Y t*Z t)⁻¹ ≤ D⁻¹ * ((X t)⁻¹+(Y t)⁻¹)
  have hu : D ≤ (X t+Y t)*Z t := hmin ht
  field_simp
  linarith only [hu]

end Profile

end Turning
end ReturnLaws
