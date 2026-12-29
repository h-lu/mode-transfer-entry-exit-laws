module

public import Statement
public import Proofs.GapUniform
public import Proofs.SecondaryBand
public import Proofs.TrackingBarrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Actual phase along the final regular interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

def costReal (e A : ℝ) := -e * Real.log |A|

def pivot (P : Passage n d m) (δ e x : ℝ) :=
  P.action e x + e * (∫ s in P.u..x, P.transport δ s)

def wave (P : Passage n d m) (δ e z x : ℝ) :=
  Real.exp ((P.pivot δ e x-z)/e)

def pace (P : Passage n d m) (δ e x : ℝ) :=
  P.lam x + e * P.transport δ x

theorem wave_pos (P : Passage n d m) (δ e z x : ℝ) : 0 < P.wave δ e z x := Real.exp_pos _

theorem pivot_start (P : Passage n d m) (δ e : ℝ) : P.pivot δ e P.u = P.action e P.u := by
  simp [pivot]

theorem wave_start (P : Passage n d m) (δ : ℝ) (he : 0 < e) (hz : z ≠ 0) :
    P.wave δ e (costReal e z) P.u = Real.exp (P.action e P.u/e) * |z| := by
  rw [wave,pivot_start,costReal,neg_mul,sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ he.ne',
      Real.exp_add,Real.exp_log (abs_pos.mpr hz)]

theorem Rate.final_diff (h : P.Rate e η) (ha : P.EntrySide γ)
    (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) :
    P.action e t - P.action e s = ∫ x in s..t, P.lam x := by
  rw [h.action_diff (ha.finish hs).1 (ha.finish ht).1]
  apply intervalIntegral.integral_congr
  intro x hx
  have hm := uIcc_subset_Icc hs ht hx
  exact h.off x (ha.finish hm).1 fun j hj => (ha.cuts j).2.2.not_ge (hm.1.trans hj.2)

theorem Rate.final_deriv (h : P.Rate e η) (ha : P.EntrySide γ)
    (ht : t ∈ Icc P.u P.v) :
    HasDerivWithinAt (P.action e) (P.lam t) (Icc P.u P.v) t := by
  have hu := left_mem_Icc.mpr ha.uv
  have hc := h.cont.mono (show Icc P.u P.v ⊆ Icc P.a P.v from fun _ hx => (ha.finish hx).1)
  have he (x) (hx : x ∈ Icc P.u P.v) := sub_eq_iff_eq_add.mp (h.final_diff ha hu hx)
  exact ((Volterra.primitive hc hu ht).add_const (P.action e P.u)).congr he (he t ht)

structure Ramp (P : Passage n d m) (δ e M : ℝ) : Prop where
  large : 1 ≤ M
  step : 0 < e
  width : P.v-P.u ≤ M
  derivative : ∀ t ∈ Icc P.u P.v,
    HasDerivWithinAt (P.pivot δ e) (P.pace δ e t) (Icc P.u P.v) t
  speed : ∀ t ∈ Icc P.u P.v, 1 ≤ M*P.pace δ e t
  slope : ∀ t ∈ Icc P.u P.v, |P.transport δ t| ≤ M
  base : ∀ t ∈ Icc P.u P.v, 1 ≤ M*P.lam t ∧ |P.lam t| ≤ M
  change : ∀ t ∈ Icc P.u P.v, |P.pivot δ e t-P.action e t| ≤ M*e
  diff : ∀ s ∈ Icc P.u P.v, ∀ t ∈ Icc P.u P.v,
    P.action e t - P.action e s = ∫ x in s..t, P.lam x

namespace Ramp
variable (h : P.Ramp δ e M)
include h

theorem pos : 0 < M := one_pos.trans_le h.large

theorem cont : ContinuousOn (P.pivot δ e) (Icc P.u P.v) :=
  fun _ ht => (h.derivative _ ht).continuousWithinAt

theorem secant (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) (hst : s ≤ t) :
    t-s ≤ M*(P.pivot δ e t-P.pivot δ e s) := by
  let f := P.pivot δ e
  let g := fun x => M*f x
  have hc : ContinuousOn g (Icc P.u P.v) := continuousOn_const.mul h.cont
  have hd (x) (hx : x ∈ interior (Icc P.u P.v)) :
      HasDerivAt g (M*P.pace δ e x) x :=
    ((h.derivative _ (interior_subset hx)).const_mul M).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  have hl (x) (hx : x ∈ interior (Icc P.u P.v)) : 1 ≤ deriv g x :=
    (h.speed _ (interior_subset hx)).trans_eq (hd x hx).deriv.symm
  have he := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) hl s hs t ht hst
  rwa [one_mul,show g t - g s = M*(P.pivot δ e t-P.pivot δ e s) from (mul_sub ..).symm] at he

theorem mono : StrictMonoOn (P.pivot δ e) (Icc P.u P.v) := by
  intro s hs t ht hst
  exact sub_pos.mp (pos_of_mul_pos_right ((sub_pos.mpr hst).trans_le
    (h.secant hs ht hst.le)) h.pos.le)

theorem inverse (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) :
    |t-s| ≤ M*|P.pivot δ e t - P.pivot δ e s| := by
  rcases le_total s t with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    exact (h.secant hs ht hh).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.pos.le)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh),abs_sub_comm]
  exact (h.secant ht hs hh).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.pos.le)

theorem wave_deriv (z : ℝ) (ht : t ∈ Icc P.u P.v) :
    HasDerivWithinAt (P.wave δ e z) (P.wave δ e z t * (P.pace δ e t/e)) (Icc P.u P.v) t :=
  (((h.derivative _ ht).sub_const z).div_const e).exp

theorem wave_cont (z : ℝ) : ContinuousOn (P.wave δ e z) (Icc P.u P.v) :=
  fun _ ht => (h.wave_deriv z ht).continuousWithinAt

theorem increasing (z : ℝ) : StrictMonoOn (P.wave δ e z) (Icc P.u P.v) :=
  fun _ hs _ ht hst => Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
    (sub_lt_sub_right (h.mono hs ht hst) z) h.step)

theorem growth (hb : b ∈ Icc P.u P.v) (hz : P.wave δ e z b ≤ 1) (hm : M ≤ N) :
    Tracking.Growth P.u b e N (P.wave δ e z) := by
  have hs : Icc P.u b ⊆ Icc P.u P.v := Icc_subset_Icc_right hb.2
  refine ⟨h.large.trans hm,h.step,((sub_le_sub_right hb.2 _).trans h.width).trans hm,
    fun _ ht => ⟨wave_pos ..,((h.increasing z).monotoneOn (hs ht) hb ht.2).trans hz⟩,?_⟩
  intro t ht
  have hv := h.speed t (hs ht)
  have hp := pos_of_mul_pos_right (one_pos.trans_le hv) h.pos.le
  refine ⟨_,(h.wave_deriv z (hs ht)).mono hs,?_⟩
  have he := h.step
  exact (le_mul_of_one_le_left (wave_pos ..).le
    (hv.trans (mul_le_mul_of_nonneg_right hm hp.le))).trans_eq (by field_simp)

end Ramp
end Passage
end ReturnLaws
