module

public import Statement
public import Proofs.ClockInBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The logarithmic singularity is integrable all the way to contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

theorem comparable_log (hc : 0 < C) (hx : 0 < x) (hy : 0 < y)
    (hh : Comparable C y (x^θ)) :
    |Real.log y - θ * Real.log x| ≤ Real.log C := by
  have ha := Real.log_le_log hh.1 hh.2.1
  have hb := Real.log_le_log hy hh.2.2
  rw [Real.log_mul hc.ne' hy.ne',Real.log_rpow hx] at ha
  rw [Real.log_mul hc.ne' hh.1.ne',Real.log_rpow hx] at hb
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem branch_log :
    IntervalIntegrable (fun x => Real.log (G.branch S x)) volume S.D.P.b (S.D.X T) := by
  obtain ⟨C,hC,_,_,hh,_⟩ := h.tracked.static.branch.2.2.2.2.2.2.2
  have hi := (intervalIntegral.intervalIntegrable_log' (a := 0)
    (b := S.D.X T-S.D.P.b)).comp_sub_right S.D.P.b
  rw [zero_add,sub_add_cancel] at hi
  have hc := (h.strip.cont.mono Ioc_subset_Icc_self).log
    (fun _ hx => (h.strip.positive _ hx).ne')
  have hd : ContinuousOn (fun x => Real.log (x-S.D.P.b)) (Ioc S.D.P.b (S.D.X T)) :=
    (continuousOn_id.sub continuousOn_const).log (fun _ hx => (sub_pos.mpr hx.1).ne')
  have he := MovingInterval.bounded h.channel.right.le
    (hc.sub (continuousOn_const.mul hd)) (fun x hx =>
      comparable_log hC (sub_pos.mpr hx.1) (h.strip.positive _ hx) (hh _ hx).2.2.1)
  simpa only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,sub_add_cancel] using
    he.add (hi.const_mul S.power)

theorem interior_integrable :
    IntervalIntegrable (P.interior S G) volume S.D.P.b (S.D.X T) := by
  obtain ⟨N,hw⟩ := h.weight
  have hc := intervalIntegral.continuousOn_primitive_interval' h.strip.transport_integrable
    left_mem_uIcc
  rw [uIcc_of_le h.channel.right.le] at hc
  have hh := h.branch_log.sub (hc.intervalIntegrable_of_Icc h.channel.right.le)
  have hi : Ioc S.D.P.b (S.D.X T) ⊆ Icc S.left (S.D.X T) :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_left h.channel.left.le)
  exact MovingInterval.product h.channel.right.le (hw.deriv_cont.mono hi)
    (fun _ hx => hw.derivative _ (hi hx)) hh

theorem interior_cont :
    ContinuousOn (fun t => ∫ x in S.D.P.b..S.D.X t, P.interior S G x) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' h.interior_integrable left_mem_uIcc
  rw [uIcc_of_le h.channel.right.le] at hc
  exact hc.comp h.strip.X_cont (fun _ ht => h.strip.coord ht)

end Delay
end Timer
end ReturnLaws
