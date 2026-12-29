module

public import Statement
public import Proofs.MiddleBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exclusion of a first loss and exponential interior comparison -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
variable {f : ℝ → Vec n} {B u z : ℝ}
namespace Middle
variable (h : P.Middle X δ e a b C M B η W Y f)
include h

theorem strict (ht : t ∈ Icc a b) (hh : P.Moderate e η a t Y) :
    ‖weighted e (P.action e) Y t‖ < ceiling η e := by
  have hu := h.uniform a (h.domain (left_mem_Icc.mpr (ht.1.trans ht.2))) t
    ⟨ht.1,(h.domain ht).2⟩
  have hd := (ContinuousLinearMap.le_of_opNorm_le _ hu _).trans
    (mul_le_mul_of_nonneg_left h.weighted_start (Real.exp_pos _).le)
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_le_add (h.approximate ht hh) hd).trans_lt (by rw [add_comm]; exact h.steps.improve))

theorem holds (ht : t ∈ Icc a b) :
    ‖weighted e (P.action e) Y t‖ < ceiling η e := by
  by_contra! he
  have hc := (h.rate.weighted_cont h.field.driven.cont).norm.mono
    ((Icc_subset_Icc_right ht.2).trans h.domain)
  obtain ⟨x,hx,h₁,h₂⟩ := first_equality ht.1 hc (h.weighted_start.trans_lt h.steps.enough) he
  apply h₁.not_lt
  apply h.strict ⟨hx.1.le,hx.2.trans ht.2⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl|h₃
  · exact h₁.le
  exact (h₂ _ ⟨hs.1,h₃⟩).le

theorem moderate (ht : t ∈ Icc a b) : P.Moderate e η a t Y :=
  fun _ hs => (h.holds (Icc_subset_Icc_right ht.2 hs)).le

theorem estimate (ht : t ∈ Icc a b) :
    let z := weighted e (P.action e) Y
    ‖z t - P.V X δ e t a (z a)‖ + ‖W t - P.star X δ e‖ + ‖Y t‖ ≤
      (3+C*M)*Real.exp (-(2*η)/e) := by
  have hm := h.moderate ht
  have hh := pow_le_pow_of_le_one (slack_pos η e).le h.steps.unit (by decide : 2 ≤ 6)
  have hv := h.steps.size
  have hw := h.steps.width
  apply (add_le_add (add_le_add (h.approximate ht hm)
    ((h.slow ht hm).trans (mul_le_mul_of_nonneg_left hh (by positivity))))
    ((h.fast ht hm).trans hh)).trans
  rw [slack_pow]
  norm_num
  exact le_of_eq (by ring)

theorem stays (ht : t ∈ Icc a b) (hw : ‖P.star X δ e - P.w₀‖ ≤ ρ/2)
    (h₀ : (1+C*M)*slack η e < ρ/2) (h₁ : slack η e < δ) (h₂ : δ ≤ ρ) :
    (W t,Y t) ∈ P.nearby ρ ∧ ‖Y t‖ < δ := by
  have hm := h.moderate ht
  have hh := pow_le_of_le_one (slack_pos η e).le h.steps.unit (by decide : 6 ≠ (0:ℕ))
  have hy := ((h.fast ht hm).trans hh).trans_lt h₁
  have hc := h.steps.size
  have hM := h.steps.width
  have hz := (h.slow ht hm).trans_lt
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt h₀)
  refine ⟨⟨mem_ball.mpr ?_,mem_ball.mpr (by simpa using hy.trans_le h₂)⟩,hy⟩
  change dist (W t) P.w₀ < ρ
  rw [dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P.star X δ e) _).trans_lt
  linarith only [hw,hz]

end Middle

end Passage
end ReturnLaws
