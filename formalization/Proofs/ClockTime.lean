module

public import Statement
public import Proofs.ClockBudget

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The coarse physical duration estimate for arbitrary feedback degree -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem average_le {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hp : 0 < p) (hx : 0 < x) (hy : ∀ u ∈ Icc a b, 0 ≤ f u) :
    (∫ u in a..b, f u) * x^p ≤ (b-a)*x*x^p + x*(∫ u in a..b, f u ^ p) := by
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hh : ∀ u ∈ Icc a b, f u * x^p ≤ x*x^p + x*(f u)^p := by
    intro u hu
    have hv := hy u hu
    rcases le_total (f u) x with hl|hl
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have ha := le_self_pow₀ ((one_le_div hx).mpr hl) hp.ne'
    rw [div_pow,div_le_div_iff₀ hx (pow_pos hx _),mul_comm _ x] at ha
    exact ha
  have hv := intervalIntegral.integral_mono_on hab (hi.mul_const (x^p))
    (intervalIntegrable_const.add (((hf.pow p).intervalIntegrable_of_Icc hab).const_mul x)) hh
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add intervalIntegrable_const
    (((hf.pow p).intervalIntegrable_of_Icc hab).const_mul x),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul,← mul_assoc] at hv
  exact hv

def columnCost (S : Shot s) (K B A : ℝ) := 2*(2*K*B + S.powerCost B A)
def clockCost (S : Shot s) (K B A : ℝ) :=
  max 1 (4*S.δ*A)*(S.right-S.start) + S.columnCost K B A

namespace Timing
variable (h : S.Timing T e d C ξ K L B A)
include h

theorem average (ht : S.Hit e d t) :
    (∫ x in S.cutPoint e d B..S.D.X t, S.m e d x) ≤
      (2*K*B + S.powerCost B A) * S.duration e d t^(1+S.power) := by
  have hq := h.duration_pos t
  have hx := Real.rpow_pos_of_pos hq S.power
  have hh := average_le (h.split ht).2 (h.m_cont ht) h.stage.p_pos hx
    (fun _ hi => (h.density ht hi).amplitude.1.le)
  rw [h.stage.power_mul hq.le] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hq (S.D.n-1))
  apply hh.trans
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.span ht) hx.le) (pow_pos hq _).le) (mul_le_mul_of_nonneg_left (h.power ht) hx.le)).trans_eq ?_
  rw [Real.rpow_add hq,Real.rpow_one,show S.duration e d t^S.D.n =
    S.duration e d t * S.duration e d t^(S.D.n-1) by rw [← pow_succ',h.stage.succ]]
  ring


theorem column_pos : 0 < S.columnCost K B A :=
  mul_pos two_pos (add_pos (mul_pos (mul_pos two_pos h.toComparison.K_pos)
    h.cut.pos) h.powerCost_pos)

theorem cost_pos : 0 < S.clockCost K B A :=
  add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (sub_nonneg.mpr (h.stage.ordered.trans h.stage.left_le))) h.column_pos

theorem duration (ht : S.Hit e d t) :
    (∫ x in S.start..S.D.X t, ‖S.y e d x‖) ≤ S.clockCost K B A*S.duration e d t^(1+S.power) := by
  have hi := h.split ht
  have ha := h.stage.ordered.trans hi.1
  have hv : ContinuousOn (S.y e d) (Icc S.start (S.D.X t)) :=
    fun _ hx => (ht.2.1.smooth_y hx).continuousAt.continuousWithinAt
  have hb := (hv.norm.mono (Icc_subset_Icc_right hi.2)).intervalIntegrable_of_Icc
    (μ := volume) ha
  have hc := (hv.norm.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc
    (μ := volume) hi.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hb hc,clockCost,add_mul]
  apply add_le_add
  · have hh := intervalIntegral.integral_mono_on ha hb intervalIntegrable_const
      (fun _ hx => h.before ht hx)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    refine hh.trans ?_
    rw [← mul_assoc,mul_comm _ (max _ _)]
    have hp := zero_le_one.trans (le_max_left 1 (4*S.δ*A))
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (h.stage.span h.cut_mem).2 _) hp)
      ((sq_le h.eps.le h.scale.unit).trans (h.scale_le t)) (sq_nonneg _)
      (mul_nonneg hp (sub_nonneg.mpr (h.stage.ordered.trans h.stage.left_le)))
  have hh := intervalIntegral.integral_mono_on hi.2 hc
    (((h.m_cont ht).intervalIntegrable_of_Icc hi.2).const_mul 2)
    (fun _ hx => (h.density ht hx).column)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (h.average ht) two_pos.le).trans_eq
    (mul_assoc _ _ _).symm)

end Timing
end Shot
end ReturnLaws
