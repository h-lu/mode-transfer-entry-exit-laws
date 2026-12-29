module

public import Statement
public import Proofs.ExteriorOffset

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Initial relaxation and the integrated variation of the dual row -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

def firstCost (K : ℝ) := K*(1+K)
def bodyCost (K : ℝ) := gain K * force K
def transient (K η a : ℝ) (ν : ℝ → ℝ) (x : ℝ) :=
  (K*2*firstCost K)*trail K η a x + (K*bodyCost K)*η*ν x

theorem first_pos (h : 0 < K) : 0 < firstCost K := by unfold firstCost; positivity
theorem body_pos (h : 0 < K) : 0 < bodyCost K := mul_pos (gain_pos h) (force_pos h)

namespace Road
variable (h : Road f g p ν a b K)
include h

theorem drift_abs (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |∫ x in s..t, drift p x| ≤ K^2*K := by
  have hi := Icc_subset_Icc hs.1 ht.2
  have hi' : uIcc s t ⊆ Icc a b := by rwa [uIcc_of_le hst]
  have hp := h.pos
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hst).trans
  refine (intervalIntegral.integral_mono_on hst
    ((h.drift_cont.mono hi').norm.intervalIntegrable)
    ((h.speed.mono hi').const_mul (K^2) |>.intervalIntegrable) ?_).trans ?_
  · intro x hx
    rw [drift,norm_neg,sq,mul_assoc]
    exact (((p x).l.le_of_opNorm_le (h.dual _ (hi hx)) _).trans
      (mul_le_mul_of_nonneg_left (h.dcol _ (hi hx)) hp.le))
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.total s hs t ⟨hst,ht.2⟩) (sq_nonneg _)

theorem drift_range (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |∫ x in s..t, drift p x| ≤ K^2*K := by
  rcases le_total s t with hl|hl
  · exact h.drift_abs hs ht hl
  rw [intervalIntegral.integral_symm,abs_neg]
  exact h.drift_abs ht hs hl

theorem relaxation (hy : Runs f η a b Y) (he : 0 < η) (hu : η*(K+2*K*K) ≤ 1/4)
    (hh : ∀ x ∈ Icc a b, ‖Y x‖ ≤ N) (ht : t ∈ Icc a b) :
    ‖offset p Y t‖ ≤ firstCost K * ‖Y a‖ * trail K η a t + bodyCost K * η * N := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hk := h.pos
  have hn := (norm_nonneg _).trans (hh _ ht)
  have hr : Lyapunov.Ready (stable ∘ g) a b η K := ⟨h.control,he,hu⟩
  have hv := hr.fast_estimate (by simp : |(1:ℝ)| = 1) (h.offset_forced hy he hh)
    (Envelope.const hk (mul_nonneg (force_pos hk).le hn)) ha ht
    (by rw [one_mul]; exact sub_nonneg.mpr ht.1)
  apply hv.trans
  refine add_le_add ?_ (le_of_eq (by unfold bodyCost; ring))
  have hi := mul_le_mul_of_nonneg_left (h.offset_bound ha Y) hk.le
  exact (mul_le_mul hi (fade_trail hk he ht.1) (fade_pos ..).le (by positivity)).trans_eq
    (by unfold firstCost; ring)

theorem slope_error (hab : a < b) (hy : Runs f η a b Y) (he : 0 < η)
    (hu : η*(K+2*K*K) ≤ 1/4) (hh : ∀ x ∈ Icc a b, ‖Y x‖ ≤ N) (ht : t ∈ Icc a b) :
    |deriv (left p) t (Y t) - drift p t * amp p Y t| ≤ transient K η a ν t * N := by
  have hk := h.pos
  have hs := h.speed_pos ht
  have hn := (norm_nonneg _).trans (hh _ ht)
  have hf := first_pos hk
  have hg := body_pos hk
  have hw := trail_pos K η a t
  rw [h.drift_error hab ht,← Real.norm_eq_abs]
  apply ((deriv (left p) t).le_of_opNorm_le (h.drow _ ht) _).trans
  apply (mul_le_mul_of_nonneg_left (h.relaxation hy he hu hh ht) (by positivity)).trans
  rw [mul_add,transient,add_mul]
  refine add_le_add ?_ (le_of_eq (by ring))
  have ha := hh _ (left_mem_Icc.mpr hab.le)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h.limit t ht).2 hk.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hf.le) hw.le)
    (by positivity) (by positivity)).trans_eq (by ring)

end Road

end Window
end ReturnLaws
