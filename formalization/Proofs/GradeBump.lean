module

public import Statement
public import Proofs.GradeDiagonal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact normalization by the central allowance -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}

def allowance (g : ℕ) (η : ℝ) := (η*logScale η)^(1/((g:ℝ)+1))

theorem allowance_limit (g : ℕ) : Tendsto (allowance g) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun η => η*logScale η) (𝓝[>] 0) (𝓝 0) := by
    simpa [lengthScale] using length_log_small 0
  have hp : 0 < 1/((g:ℝ)+1) := by positivity
  have hh := ht.rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hh
  exact hh

theorem allowance_pos (g : ℕ) (he : 0 < η) (hl : 0 < logScale η) :
    0 < allowance g η := Real.rpow_pos_of_pos (mul_pos he hl) _

theorem allowance_le (g : ℕ) (he : 0 < η) (hl : 0 < logScale η) (ht : η*logScale η ≤ 1) :
    η*logScale η ≤ allowance g η := by
  have h₀ : 1 / ((g:ℝ)+1) ≤ 1 := (one_div_le_one_div_of_le one_pos
    (show 1 ≤ (g:ℝ)+1 by simp)).trans_eq (by simp)
  exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge (mul_pos he hl) ht h₀)

theorem allowance_small (g : ℕ) (hR : 0 < R) (hC : 0 < C) (ht : 0 < tol) :
    Small fun η => 0 < 2*R*C*allowance g η ∧ 2*R*C*allowance g η < tol ∧
      η < tol * (2*R*C*allowance g η) := by
  have hp : 0 < tol * (2*R*C) := by positivity
  have hi := (allowance_limit g).const_mul (2*R*C)
  rw [mul_zero] at hi
  have hu : Tendsto (fun η => η*logScale η) (𝓝[>] 0) (𝓝 0) := by
    simpa [lengthScale] using length_log_small 0
  filter_upwards [hi.eventually (gt_mem_nhds ht),self_mem_nhdsWithin,
    hu.eventually (gt_mem_nhds zero_lt_one),
    logScale_tendsto.eventually (eventually_gt_atTop (1/(tol*(2*R*C))))]
    with η hh he hs hl
  have hη : 0 < η := he
  have h₀ := (one_div_pos.mpr hp).trans hl
  refine ⟨mul_pos (by positivity) (allowance_pos _ hη h₀),hh,?_⟩
  rw [← mul_assoc]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (allowance_le g hη h₀ hs.le) hp.le)
  rw [mul_left_comm]
  exact lt_mul_of_one_lt_right hη ((div_lt_iff₀' hp).mp hl)

theorem bump_eq (g : ℕ) (R C η : ℝ) :
    bump g R C η = (Icc (-R) R).indicator (fun _ => C * allowance g η) := by
  ext t
  simp only [bump,allowance,indicator,mem_Icc,abs_le]

theorem bump_integral (g : ℕ) (hR : 0 < R) (ha : a < -R) (hb : R < b) (C η : ℝ) :
    (∫ t in a..b, bump g R C η t) = 2*R*C*allowance g η := by
  have hr := neg_le_self hR.le
  have hs : Icc (-R) R ⊆ Ioc a b := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans hb.le⟩
  rw [bump_eq,intervalIntegral.integral_of_le (ha.le.trans (hr.trans hb.le)),
    setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr hs,setIntegral_const,
    Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hr),smul_eq_mul]
  ring

theorem scaled_integral (G : Graded n g q) (ha : 0 < S.α) (f : ℝ → ℝ) (u v : ℝ) :
    (∫ x in u..v, S.α * f (S.t G.c x)) =
      S.α^2 * ∫ t in S.t G.c u..S.t G.c v, f t := by
  rw [intervalIntegral.integral_const_mul,Scale.t,Scale.t]
  change S.α * (∫ x in u..v, (fun y => f (y/S.α)) (x-G.c)) = _
  rw [intervalIntegral.integral_comp_sub_right (fun y => f (y/S.α)),
    intervalIntegral.integral_comp_div f ha.ne',smul_eq_mul,sq,mul_assoc]


theorem bump_integrable (g : ℕ) (R C η a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => bump g R C η (f x)) volume a b := by
  have hh : MeasurableSet (f ⁻¹' Icc (-R) R) := hf.measurable measurableSet_Icc
  have hi : IntegrableOn (fun _ : ℝ => C * allowance g η) (uIcc a b) :=
    integrableOn_const (by simp)
  rw [bump_eq]
  exact (hi.indicator hh).intervalIntegrable

theorem plus_eq (G : Graded n g q) (k : ℕ) (R C : ℝ) (ha : 0 < S.α) :
    G.plusRate k R C S = fun x => G.rate (gradeOrder k) S x + S.α * bump g R C S.η (S.t G.c x) :=
  funext fun x => (sub_eq_iff_eq_add'.mp (G.plus_sub k R C ha x))

theorem plus_integrable (ha : 0 < S.α)
    (hi : IntervalIntegrable (G.rate (gradeOrder k) S) volume u v) (R C : ℝ) :
    IntervalIntegrable (G.plusRate k R C S) volume u v := by
  rw [G.plus_eq k R C ha]
  exact hi.add ((bump_integrable g R C S.η u v (f := S.t G.c)
    (by unfold Scale.t; fun_prop)).const_mul S.α)

theorem plus_integral (ha : 0 < S.α)
    (hi : IntervalIntegrable (G.rate (gradeOrder k) S) volume u v) (R C : ℝ) :
    (∫ x in u..v, G.plusRate k R C S x) - (∫ x in u..v, G.rate (gradeOrder k) S x) =
      S.α^2 * ∫ t in S.t G.c u..S.t G.c v, bump g R C S.η t := by
  rw [← intervalIntegral.integral_sub (plus_integrable ha hi R C) hi,← scaled_integral G ha]
  exact intervalIntegral.integral_congr fun x _ => G.plus_sub _ _ _ ha _

end Graded
end ReturnLaws
