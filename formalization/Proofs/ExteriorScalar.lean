module

public import Statement
public import Proofs.ExteriorDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The scalar transported amplitude to first order on an interval of variable length -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

def growthCap (K : ℝ) := Real.exp (K^2*K)
def lag (K : ℝ) := growthCap K * (K*2*firstCost K / decay K + K*bodyCost K*K)
def lineGain (p : ℝ → Line n) (a t : ℝ) := Real.exp (∫ x in a..t, drift p x)

theorem map_scalar (p : ℝ → Line n) (t a : ℝ) :
    transport p t a = lineGain p a t • outer (p t).r (p a).l := by
  unfold transport lineGain drift
  rw [intervalIntegral.integral_neg]
  rfl

theorem growth_pos (K : ℝ) : 0 < growthCap K := Real.exp_pos _
theorem lag_pos (hk : 0 < K) : 0 < lag K := by
  have hf := first_pos hk
  have hb := body_pos hk
  have hd := decay_pos hk
  exact mul_pos (growth_pos K) (by positivity)

theorem scalar_pos (p : ℝ → Line n) (a t : ℝ) : 0 < lineGain p a t := Real.exp_pos _

namespace Road
variable (h : Road f g p ν a b K)
include h

theorem scalar_range (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (growthCap K)⁻¹ ≤ lineGain p s t ∧ lineGain p s t ≤ growthCap K := by
  rw [growthCap,lineGain,← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp (h.drift_range hs ht)

theorem transient_cont (η : ℝ) : ContinuousOn (transient K η a ν) (Icc a b) := by
  have hc : Continuous (trail K η a) := continuous_iff_continuousAt.mpr fun x =>
    (trail_deriv K η a x).continuousAt
  exact (hc.continuousOn.const_mul _).add (h.speed.const_mul _)

theorem transient_bound (he : 0 < η) (ht : t ∈ Icc a b) :
    growthCap K * (∫ x in a..t, transient K η a ν x) ≤ lag K * η := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hk := h.pos
  have hf := first_pos hk
  have hb := body_pos hk
  have hc : Continuous (trail K η a) := continuous_iff_continuousAt.mpr fun x =>
    (trail_deriv K η a x).continuousAt
  have hi := (h.speed.mono (uIcc_subset_Icc ha ht)).intervalIntegrable (μ := volume)
  unfold transient
  rw [intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable _ _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (Graded.trail_integral he hk a t)
    (by positivity : 0 ≤ K*2*firstCost K)) (mul_le_mul_of_nonneg_left (h.total a ha t ht)
      (by positivity : 0 ≤ K*bodyCost K*η))
  exact (mul_le_mul_of_nonneg_left hh (growth_pos K).le).trans_eq (by unfold lag; ring)

theorem transport_error (hab : a < b) (hy : Runs f η a b Y) (he : 0 < η)
    (hu : η*(K+2*K*K) ≤ 1/4) (hh : ∀ x ∈ Icc a b, ‖Y x‖ ≤ N) (ht : t ∈ Icc a b) :
    |amp p Y t - lineGain p a t * amp p Y a| ≤ lag K * η * N := by
  have hn := (norm_nonneg _).trans (hh _ ht)
  have hv := Graded.scalar_transport (f := amp p Y) (left_mem_Icc.mpr hab.le) ht ht.1
    h.drift_cont (fun _ hx => h.drift_range hx ht) ((h.transient_cont η).mul_const N)
    (fun _ hx => ⟨_,h.amp_deriv hy hx,h.slope_error hab hy he hu hh hx⟩)
  rw [intervalIntegral.integral_mul_const,← mul_assoc] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (h.transient_bound he ht) hn)

end Road

end Window
end ReturnLaws
