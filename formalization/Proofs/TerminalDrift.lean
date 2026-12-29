module

public import Statement
public import Proofs.TerminalRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Displacement, separation and retention of physical competitors inside the chart -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W' : ℝ → Vec d} {Y' : ℝ → Vec n} {w' : Vec d} {y' : Vec n}

theorem span {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (ht : t ∈ Icc a b) (hm : b-a ≤ M)
    (hd : ∀ s ∈ Icc a b, ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ C) :
    ‖f t - f a‖ ≤ C*M := by
  have h (s) (hs : s ∈ Icc a b) := (hd s hs).choose_spec
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hl := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (h s hs).1.differentiableAt)
    (fun s hs => by rw [(h s hs).1.deriv]; exact (h s hs).2) ha ht
  have hc := (norm_nonneg _).trans (h a ha).2
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 a).trans hm) hc)

namespace Segment
variable (h : R.Segment i e a b W Y) (hl : R.Bounds L)
include h hl

theorem moved (hm : b-a ≤ M) (hy : ∀ x ∈ Icc a b, ‖Y x‖ ≤ U)
    (ht : t ∈ Icc a b) : ‖W t - W a‖ ≤ L*U*M :=
  span ht hm (fun _ hx => ⟨_,(h _ hx).1,(hl.slow_le ..).trans
    (mul_le_mul_of_nonneg_left (hy _ hx) hl.pos.le)⟩)

theorem separation (h' : R.Segment i e a b W' Y') (hm : b-a ≤ M) (hw : W a = W' a)
    (hy : ∀ x ∈ Icc a b, ‖Y x-Y' x‖ ≤ U) (hz : ∀ x ∈ Icc a b, ‖Y' x‖ ≤ c)
    (hs : L*c*M ≤ 1/2) (ht : t ∈ Icc a b) : ‖W t - W' t‖ ≤ 2*L*M*U := by
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ (h.slow_cont.sub h'.slow_cont).norm
  have hw' : (W-W') a = 0 := sub_eq_zero.mpr hw
  have h₀ : ‖(W-W') x - (W-W') a‖ ≤ (L*U+L*c*‖(W-W') x‖)*M := by
    apply span hx hm
    intro s h₁
    refine ⟨_,(h s h₁).1.sub (h' s h₁).1,(hl.slow_pair ..).trans ?_⟩
    have hc := (norm_nonneg _).trans (hz _ h₁)
    exact add_le_add (mul_le_mul_of_nonneg_left (hy _ h₁) hl.pos.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left (hz _ h₁) hl.pos.le)
        (hh h₁) (norm_nonneg _) (mul_nonneg hl.pos.le hc))
  rw [hw',sub_zero] at h₀
  apply (show ‖W t-W' t‖ ≤ ‖(W-W') x‖ from hh ht).trans
  linarith only [h₀,mul_le_mul_of_nonneg_right hs (norm_nonneg ((W-W') x))]

end Segment

theorem competitor (hl : R.Bounds L) (hi : i ∈ K) (he : e ∈ Icc 0 ρ)
    (hab : a ≤ b) (hs : Icc a b ⊆ Icc (D i).a (D i).v)
    (hm : b-a ≤ M) (hy : ∀ x ∈ Icc a b, ‖Y x‖ ≤ c)
    (hc : c < ρ) (hw : ‖W a-(D i).w₀‖ + L*c*M < ρ)
    (h : (D i).Straight e a b W Y) : R.Segment i e a b W Y := by
  have ha := left_mem_Icc.mpr hab
  have hn := (norm_nonneg _).trans (hy a ha)
  have hm' := (sub_nonneg.mpr hab).trans hm
  have hp := hl.pos
  have hv (x) (hx : x ∈ Icc a b) : Y x ∈ ball (0:Vec n) ρ := by
    rw [mem_ball,dist_zero_right]
    exact (hy x hx).trans_lt hc
  apply (segment_iff hi he hs _).mpr h
  intro x hx
  refine ⟨?_,hv x hx⟩
  change W x ∈ ball (D i).w₀ ρ
  rw [mem_ball,dist_eq_norm]
  by_contra! he'
  obtain ⟨r,hr,hρ⟩ := exists_between hw
  have h₀ : ‖W a-(D i).w₀‖ < r := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hr
  have hd : ContinuousOn W (Icc a x) := fun t ht =>
    (h t (Icc_subset_Icc_right hx.2 ht)).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,heq,ht'⟩ := first_equality hx.1 (hd.sub continuousOn_const).norm h₀
    (hρ.le.trans he')
  have ht₀ : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (ht.2.trans hx.2)
  have h₁ : R.Segment i e a t W Y := by
    refine (segment_iff hi he (ht₀.trans hs) ?_).mpr (fun _ hu => h _ (ht₀ hu))
    intro u hu
    refine ⟨?_,hv u (ht₀ hu)⟩
    change W u ∈ ball (D i).w₀ ρ
    rw [mem_ball,dist_eq_norm]
    rcases hu.2.eq_or_lt with h₂|h₂
    · subst u; exact heq.trans_lt hρ
    exact (ht' u ⟨hu.1,h₂⟩).trans hρ
  have hz := h₁.moved hl ((sub_le_sub_right (ht.2.trans hx.2) a).trans hm)
    (fun _ hu => hy _ (ht₀ hu)) (right_mem_Icc.mpr ht.1.le)
  exact hr.not_ge (heq.symm.le.trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (W a) _).trans ((add_le_add_left hz _).trans_eq (add_comm ..))))

end Plant
end Passage
end ReturnLaws
