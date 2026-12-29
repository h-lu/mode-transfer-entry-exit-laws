module

public import Statement
public import Proofs.ClockRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Elapsed time on the actual interval ending at the first hit -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

def actual (P : Timer s) (S : Shot s) (e d x : ℝ) := P.k x (S.y e d x) e
def rest (P : Timer s) (e x : ℝ) := P.k x 0 e
def excess (P : Timer s) (S : Shot s) (e d x : ℝ) := P.actual S e d x - P.rest e x

structure Reading (P : Timer s) (S : Shot s) (r K e d t : ℝ) : Prop where
  stage : S.Stage
  tube : P.Tube S.start S.right r K
  small : S.δ ≤ r
  eps : e ∈ Ioc 0 r
  hit : S.Hit e d t

namespace Reading
variable (h : P.Reading S r K e d t)
include h

theorem ordered : S.start ≤ S.D.X t := h.hit.ordered.le

theorem within (hx : x ∈ Icc S.start (S.D.X t)) : x ∈ Icc S.start S.right :=
  Icc_subset_Icc_right (h.stage.span (Ioc_subset_Icc_self h.hit.1)).2 hx

theorem bound (hx : x ∈ Icc S.start (S.D.X t)) : ‖S.y e d x‖ ≤ r :=
  (Shot.StopAt.bound (.inl h.hit) hx).trans h.small

theorem inside (hx : x ∈ Icc S.start (S.D.X t)) :
    (x,S.y e d x,e) ∈ Feedback.region s S.start S.right r :=
  ⟨h.within hx,by simpa using h.bound hx,Ioc_subset_Icc_self h.eps⟩

theorem smooth (hx : x ∈ Icc S.start (S.D.X t)) :
    ContDiffAt ℝ ∞ (P.actual S e d) x :=
  (SmoothNear.at_point h.tube.smooth (h.inside hx)).comp x
    (f := fun x => (x,S.y e d x,e))
    (contDiffAt_id.prodMk ((h.hit.2.1.smooth_y hx).prodMk contDiffAt_const))

theorem cont : ContinuousOn (P.actual S e d) (Icc S.start (S.D.X t)) :=
  fun _ hx => (h.smooth hx).continuousAt.continuousWithinAt

theorem baseline_cont : ContinuousOn (P.rest e) (Icc S.start (S.D.X t)) := by
  intro x hx
  have hz : (x,(0:Vec s),e) ∈ Feedback.region s S.start S.right r :=
    ⟨h.within hx,Metric.mem_closedBall_self h.tube.radius.le,Ioc_subset_Icc_self h.eps⟩
  exact ((h.tube.smooth.at_point hz).continuousAt.comp (f := fun x => (x,0,e))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

theorem excess_cont : ContinuousOn (P.excess S e d) (Icc S.start (S.D.X t)) :=
  h.cont.sub h.baseline_cont

theorem derivative (hx : x ∈ Icc S.start (S.D.X t)) :
    0 < P.actual S e d x ∧ HasDerivAt (P.elapsed S e d) (P.actual S e d x / e) x := by
  refine ⟨h.tube.positive _ (h.inside hx),?_⟩
  have hi : IntervalIntegrable (P.actual S e d) volume S.start x :=
    (h.cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hc := (h.smooth hx).of_le (m := 1) (by simp)
  obtain ⟨W,hW,ho,hh⟩ := mem_nhds_iff.mp (hc.eventually (by simp))
  have hm : StronglyMeasurableAtFilter (P.actual S e d) (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter ho
      (fun _ hy => (show ContDiffAt ℝ 1 (P.actual S e d) _ from hW hy).continuousAt) _ hh
  exact (intervalIntegral.integral_hasDerivAt_right hi hm hc.continuousAt).div_const e

theorem identity :
    e*P.elapsed S e d (S.D.X t) - P.baseline S e (S.D.X t) =
      ∫ x in S.start..S.D.X t, P.excess S e d x := by
  unfold excess
  rw [elapsed,mul_div_cancel₀ _ h.eps.1.ne',
    intervalIntegral.integral_sub (h.cont.intervalIntegrable_of_Icc h.ordered)
      (h.baseline_cont.intervalIntegrable_of_Icc h.ordered)]
  rfl


theorem diff_le (hx : x ∈ Icc S.start (S.D.X t)) :
    |P.excess S e d x| ≤ K*‖S.y e d x‖ := by
  simpa only [sub_zero] using! h.tube.vary (h.within hx) (h.bound hx)
    ((norm_zero (E := Vec s)).le.trans h.tube.radius.le) (Ioc_subset_Icc_self h.eps)

theorem coarse :
    |e * P.elapsed S e d (S.D.X t) - P.baseline S e (S.D.X t)| ≤
      K * (∫ x in S.start..S.D.X t, ‖S.y e d x‖) := by
  have hy : ContinuousOn (S.y e d) (Icc S.start (S.D.X t)) :=
    fun _ hx => (h.hit.2.1.smooth_y hx).continuousAt.continuousWithinAt
  rw [h.identity,← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm h.ordered).trans
    (intervalIntegral.integral_mono_on h.ordered
      (h.excess_cont.norm.intervalIntegrable_of_Icc h.ordered)
      ((hy.norm.intervalIntegrable_of_Icc h.ordered).const_mul _)
      (fun _ hx => by rw [Real.norm_eq_abs]; exact h.diff_le hx))

theorem exit (hY : ‖S.y e d (S.D.X t) - G.Y 0 (S.D.X t) (G.level S (S.D.X t))‖ ≤ C*e)
    (hI : (∫ x in S.start..S.D.X t, ‖S.y e d x‖) ≤
      B*(S.length e d + max t 0)^(1+S.power)) (hq : 0 < S.length e d + max t 0) :
    P.Exit S G e d t (max C (K*B)) := by
  refine ⟨Ioc_subset_Icc_self h.hit.1,by simp [elapsed],h.cont,h.baseline_cont,fun _ hx =>
    h.derivative hx,hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.eps.1.le),?_,?_⟩
  · have hi := h.coarse.trans (mul_le_mul_of_nonneg_left hI h.tube.pos.le)
    rw [← mul_assoc] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_pos_of_pos hq _).le)
  intro he
  rw [← sub_eq_zero,h.identity]
  have hz : EqOn (P.excess S e d) (fun _ => 0) (uIcc S.start (S.D.X t)) := by
    rw [uIcc_of_le h.ordered]
    exact fun _ hx => sub_eq_zero.mpr (he hx)
  rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_zero]

end Reading
end Timer
end ReturnLaws
