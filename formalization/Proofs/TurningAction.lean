module

public import Statement
public import Proofs.TurningPieces
public import Proofs.TurningStable

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth dependence of the full signed square-root integrals -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

theorem three {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : a < l) (hg : l < r) (hb : r < b) :
    (∫ t in a..b, f t) = (∫ t in a..l, f t) + (∫ t in l..r, f t) + (∫ t in r..b, f t) := by
  have hl : l ∈ Icc a b := ⟨ha.le,(hg.trans hb).le⟩
  have hr : r ∈ Icc a b := ⟨(ha.trans hg).le,hb.le⟩
  have hab := (ha.trans (hg.trans hb)).le
  have hi {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :=
    (hf.mono (uIcc_subset_Icc hx hy)).intervalIntegrable (μ := volume)
  rw [intervalIntegral.integral_add_adjacent_intervals (hi (left_mem_Icc.mpr hab) hl) (hi hl hr),
    intervalIntegral.integral_add_adjacent_intervals (hi (left_mem_Icc.mpr hab) hr)
      (hi hr (right_mem_Icc.mpr hab))]

theorem zero_piece {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, f t ≤ 0) :
    (∫ t in a..b, Real.sqrt (max (f t) 0)) = 0 := by
  have he : EqOn (fun t => Real.sqrt (max (f t) 0)) (fun _ => 0) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    simp only [max_eq_right (hf _ ht),Real.sqrt_zero]
  rw [intervalIntegral.integral_congr he]
  simp

theorem root_cont {f : ℝ → ℝ} (h : ContinuousOn f (Icc a b)) :
    ContinuousOn (positiveRoot f) (Icc a b) :=
  ((continuous_id'.max (continuous_const (y := (0:ℝ)))).comp_continuousOn h).sqrt

theorem split {f : ℝ → ℝ} (h : Turns f a l r b) (hc : ContinuousOn f (Icc a b)) :
    theta f a b = theta f l r ∧
    (∫ t in a..b, positiveRoot f t) =
      (∫ t in a..l, positiveRoot f t) + ∫ t in r..b, positiveRoot f t := by
  obtain ⟨ha,hg,hb,hl,hr,_,_,hn,hp⟩ := h
  constructor
  · have h₁ : ∀ t ∈ Icc a l, -f t ≤ 0 := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl|hu
      · simp [hl]
      exact neg_nonpos.mpr (hp t (.inl ⟨ht.1,hu⟩)).le
    have h₂ : ∀ t ∈ Icc r b, -f t ≤ 0 := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl|hu
      · simp [hr]
      exact neg_nonpos.mpr (hp t (.inr ⟨hu,ht.2⟩)).le
    have he := three (root_cont (f := fun t => -f t) hc.neg) ha hg hb
    unfold positiveRoot at he
    rw [zero_piece (f := fun t => -f t) ha.le h₁,zero_piece (f := fun t => -f t) hb.le h₂,
      zero_add,add_zero] at he
    exact he
  have h₀ : ∀ t ∈ Icc l r, f t ≤ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hu
    · exact hl.le
    rcases ht.2.eq_or_lt with rfl|hv
    · exact hr.le
    exact (hn _ ⟨hu,hv⟩).le
  rw [three (root_cont hc) ha hg hb,show (∫ t in l..r, positiveRoot f t) = 0 from
    zero_piece hg.le h₀,add_zero]

namespace Profile
variable (h : Profile Q p a b)
include h

theorem continuous : ∀ᶠ e in 𝓝 p, ContinuousOn (Q e) (Icc a b) := by
  have hc : ∀ᶠ e in 𝓝 p, ∀ t ∈ Icc a b, ContDiffAt ℝ 0 (Function.uncurry Q) (e,t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((h.smooth t ht).of_le (m := 0) (by simp)).eventually (by simp)
  exact hc.mono fun e he t ht => ((he t ht).continuousAt.comp
    (f := fun x => (e,x)) (x := t) (by fun_prop)).continuousWithinAt

theorem phase : ContDiffAt ℝ ∞ (fun e => theta (Q e) a b) p := by
  apply h.middle.congr_of_eventuallyEq
  filter_upwards [h.stable,h.continuous] with e ht hc
  exact (split ht hc).1

theorem growth : ContDiffAt ℝ ∞ (fun e => ∫ t in a..b, positiveRoot (Q e) t) p := by
  apply (h.before.add h.after_turn).congr_of_eventuallyEq
  filter_upwards [h.stable,h.continuous] with e ht hc
  exact (split ht hc).2

end Profile

end Turning
end ReturnLaws
