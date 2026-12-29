module

public import Statement
public import Proofs.MiddleScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Nonlinear comparison up to a putative first loss of the normalized bound -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
variable {f : ℝ → Vec n} {B u z : ℝ}



structure Middle (P : Passage n d m) (X : ℝ → ℝ) (δ e a b C M B η : ℝ)
    (W : ℝ → Vec d) (Y f : ℝ → Vec n) : Prop where
  steps : Space C M B η e
  domain : Icc a b ⊆ Icc P.a P.v
  width : b-a ≤ M
  field : P.Forced X δ e C W Y f
  rate : P.Rate e η
  negative : ∀ x ∈ Icc a b, P.action e x ≤ -(8*η)
  weighted_start : ‖weighted e (P.action e) Y a‖ ≤ B
  slow_start : ‖W a - P.star X δ e‖ ≤ Real.exp (-(8*η)/e)
  uniform : OnPairs P.a P.v (fun s t => ‖P.V X δ e t s‖ ≤ Real.exp (η/e))

def Moderate (P : Passage n d m) (e η a t : ℝ) (Y : ℝ → Vec n) :=
  ∀ s ∈ Icc a t, ‖weighted e (P.action e) Y s‖ ≤ ceiling η e

namespace Middle
variable (h : P.Middle X δ e a b C M B η W Y f)
include h

theorem fast (ht : t ∈ Icc a b) (hh : P.Moderate e η a t Y) :
    ‖Y t‖ ≤ slack η e^6 := by
  rw [unweight e (P.action e)]
  exact h.steps.physical (h.negative _ ht) (hh _ (right_mem_Icc.mpr ht.1))

theorem slow (ht : t ∈ Icc a b) (hh : P.Moderate e η a t Y) :
    ‖W t - P.star X δ e‖ ≤ (1+C*M)*slack η e^6 := by
  have hp := slack_pos η e
  have hc := h.steps.size
  have hm := h.steps.width
  choose v hv hb using h.field.slow
  have hd (s) (hs : s ∈ Icc a t) : ‖v s‖ ≤ C * slack η e^6 := by
    have hu : P.Moderate e η a s Y := fun _ hx => hh _ (Icc_subset_Icc_right hs.2 hx)
    exact (hb s).trans (mul_le_mul_of_nonneg_left
      (h.fast (Icc_subset_Icc_right ht.2 hs) hu) hc.le)
  have hw := (convex_Icc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hv s).hasDerivWithinAt) hd (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hw
  have hz : ‖W a - P.star X δ e‖ ≤ slack η e^8 := by
    rw [slack_pow]; norm_num; exact h.slow_start
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W a) _).trans
  apply (add_le_add (hw.trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub ht.2 (le_refl a)).trans h.width) (by positivity)))
    (hz.trans (pow_le_pow_of_le_one hp.le h.steps.unit (by decide : 6 ≤ 8)))).trans
  exact le_of_eq (by ring)

theorem forcing (ht : t ∈ Icc a b) (hh : P.Moderate e η a t Y) :
    ‖weighted e (P.action e) f t‖ ≤ overhead C M * slack η e^4 := by
  have hp := slack_pos η e
  have hc := h.steps.size
  have hm := h.steps.width
  have hb := h.field.bound _ (h.domain ht)
  rw [weighted_norm]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  rw [← mul_assoc,mul_comm (Real.exp _),mul_assoc,← weighted_norm]
  have hz := mul_le_mul_of_nonneg_left (add_le_add (h.slow ht hh) (h.fast ht hh)) hc.le
  apply le_trans (mul_le_mul hz (hh _ (right_mem_Icc.mpr ht.1)) (norm_nonneg _) (by positivity))
  unfold overhead ceiling
  apply le_of_eq
  field_simp
  ring

theorem transported (ht : t ∈ Icc a b) (hh : P.Moderate e η a t Y) (hs : s ∈ Icc a t) :
    ‖P.V X δ e t s (weighted e (P.action e) f s)‖ ≤ overhead C M * slack η e^3 := by
  have hp := slack_pos η e
  have hw := Icc_subset_Icc_right ht.2 hs
  have hf := h.forcing hw (fun _ hx => hh _ (Icc_subset_Icc_right hs.2 hx))
  have hu := h.uniform s (h.domain hw) t ⟨hs.2,(h.domain ht).2⟩
  apply (ContinuousLinearMap.le_of_opNorm_le _ hu _).trans
  apply (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans
  rw [← slack_inv]
  exact le_of_eq (by field_simp)

theorem approximate (ht : t ∈ Icc a b) (hh : P.Moderate e η a t Y) :
    let z := weighted e (P.action e) Y
    ‖z t - P.V X δ e t a (z a)‖ ≤ slack η e^2 := by
  have hp := slack_pos η e
  have hc := overhead_pos h.steps.size h.steps.width
  have he := h.steps.small
  have hd : Icc a t ⊆ Icc P.a P.v := (Icc_subset_Icc_right ht.2).trans h.domain
  have hu := (h.field.driven.restrict hd).uniform ht.1 he
    (fun _ hs => h.rate.action_diff (hd hs) (h.domain ht)) (fun _ hs => h.transported ht hh hs)
  exact hu.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((sub_le_sub ht.2 (le_refl a)).trans h.width) (by positivity)) (by positivity)).trans
      h.steps.contribution)

end Middle

end Passage
end ReturnLaws
