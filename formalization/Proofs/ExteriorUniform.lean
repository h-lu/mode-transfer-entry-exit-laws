module

public import Statement
public import Proofs.ExteriorScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Closing the sup norm estimate uniformly in the length of the regular piece -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

def cost (K : ℝ) := firstCost K + growthCap K*K
def errorCost (K : ℝ) := bodyCost K + lag K

theorem cost_pos (hk : 0 < K) : 0 < cost K := add_pos (first_pos hk) (mul_pos (growth_pos _) hk)
theorem error_pos (hk : 0 < K) : 0 < errorCost K := add_pos (body_pos hk) (lag_pos hk)

structure Slow (K η : ℝ) : Prop where
  pos : 0 < η
  ready : η*(K+2*K*K) ≤ 1/4
  small : errorCost K*η ≤ 1/2

theorem slow (K : ℝ) : Small fun η => Slow K η := by
  filter_upwards [ScaleLimit.pos,ScaleLimit.mul_small (K+2*K*K) (by norm_num : (0:ℝ)<1/4),
    ScaleLimit.mul_small (errorCost K) (by norm_num : (0:ℝ)<1/2)] with η he hu hv
  exact ⟨he,by rw [mul_comm]; exact hu.le,hv.le⟩

theorem Runs.cont (h : Runs f η a b Y) : ContinuousOn Y (Icc a b) :=
  fun x hx => (h x hx).continuousWithinAt

namespace Road
variable (h : Road f g p ν a b K)
include h

theorem rough (hab : a < b) (hy : Runs f η a b Y) (he : Slow K η)
    (hh : ∀ x ∈ Icc a b, ‖Y x‖ ≤ N) (ht : t ∈ Icc a b) :
    ‖Y t‖ ≤ cost K*‖Y a‖ + errorCost K*η*N := by
  have ha := left_mem_Icc.mpr hab.le
  have hk := h.pos
  have hw : trail K η a t ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos hk).le)
        (sub_nonneg.mpr ht.1)) he.pos.le
  have hc := h.relaxation hy he.pos he.ready hh ht
  have hc' := hc.trans (add_le_add (mul_le_of_le_one_right
    (mul_nonneg (first_pos hk).le (norm_nonneg _)) hw) le_rfl)
  have hq := h.transport_error hab hy he.pos he.ready hh ht
  have hq' := norm_le_norm_sub_add (amp p Y t) (lineGain p a t * amp p Y a)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (scalar_pos p a t)] at hq'
  have hp := hq'.trans (add_le_add hq (mul_le_mul (h.scalar_range ha ht).2
    (h.amp_bound ha Y) (abs_nonneg _) (growth_pos _).le))
  have hm := norm_le_norm_sub_add (Y t) (amp p Y t • (p t).r)
  rw [norm_smul,Real.norm_eq_abs,h.line.norm ht,mul_one] at hm
  exact (hm.trans (add_le_add hc' hp)).trans_eq (by unfold cost errorCost; ring)

theorem uniform (hab : a < b) (hy : Runs f η a b Y) (he : Slow K η) :
    ∀ x ∈ Icc a b, ‖Y x‖ ≤ 2*cost K*‖Y a‖ := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hy.cont.norm
  have hp := h.rough hab hy he (N := ‖Y z‖) (fun _ hx => hm hx) hz
  have hh := mul_le_mul_of_nonneg_right he.small (norm_nonneg (Y z))
  intro x hx
  exact (show ‖Y x‖ ≤ ‖Y z‖ from hm hx).trans (by linarith only [hp,hh])

end Road

end Window
end ReturnLaws
