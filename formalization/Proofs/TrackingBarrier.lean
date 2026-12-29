module

public import Statement
public import Proofs.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Comparison by a boundary in slow time and exponential amplitude -/

set_option synthInstance.maxHeartbeats 180000
namespace Tracking
variable {n d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ → ℝ} {e a b t x s M C B μ z : ℝ} {A : ℝ → Op n} {Y v : ℝ → Vec n}
  {W : ℝ → Vec d}


theorem compare {f : ℝ → E} {g : ℝ → ℝ} (hab : a ≤ b) (h₀ : ‖f a‖ ≤ g a)
    (h : ∀ t ∈ Icc a b, ∃ u v, HasDerivWithinAt f u (Icc a b) t ∧
      HasDerivWithinAt g v (Icc a b) t ∧ ‖u‖ ≤ v) : ‖f b‖ ≤ g b := by
  choose! u v hu hv hb using h
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun _ ht => (hu _ ht).continuousWithinAt)
    (fun _ ht => (hu _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    h₀ (fun _ ht => (hv _ ht).continuousWithinAt)
    (fun _ ht => (hv _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ ht => hb _ (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)

def steep (M : ℝ) := 8*M^3

def cap (M : ℝ) := steep M * Real.exp (steep M*(M+1))

def curve (a M : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  steep M * Real.exp (steep M*(t-a+p t))

structure Growth (a b e M : ℝ) (p : ℝ → ℝ) : Prop where
  large : 1 ≤ M
  step : 0 < e
  width : b-a ≤ M
  value : ∀ t ∈ Icc a b, p t ∈ Ioc (0:ℝ) 1
  rises : ∀ t ∈ Icc a b, ∃ u, HasDerivWithinAt p u (Icc a b) t ∧ p t ≤ M*e*u

namespace Growth
variable (h : Growth a b e M p)
include h

theorem pos : 0 < M := one_pos.trans_le h.large

theorem cont : ContinuousOn p (Icc a b) := fun x hx =>
  (h.rises x hx).choose_spec.1.continuousWithinAt

theorem boundary : ContinuousOn (curve a M p) (Icc a b) :=
  by have := h.cont; unfold curve; fun_prop

theorem restrict (ht : t ∈ Icc a b) : Growth a t e M p := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine ⟨h.large,h.step,(sub_le_sub_right ht.2 _).trans h.width,fun _ hx => h.value _ (hs hx),?_⟩
  intro x hx
  obtain ⟨u,hu,hv⟩ := h.rises x (hs hx)
  exact ⟨u,hu.mono hs,hv⟩

theorem lower (ht : t ∈ Icc a b) : 4*M^2 < curve a M p t := by
  have hm := h.pos
  have hs : 0 < steep M := by unfold steep; positivity
  have hv := (h.value _ ht).1
  have hx := sub_nonneg.mpr ht.1
  have hp : 1 ≤ Real.exp (steep M*(t-a+p t)) := Real.one_le_exp_iff.mpr (by positivity)
  apply lt_of_lt_of_le _ (le_mul_of_one_le_right hs.le hp)
  unfold steep
  nlinarith only [mul_le_mul_of_nonneg_right h.large (sq_nonneg M),sq_pos_of_pos hm]

theorem one (ht : t ∈ Icc a b) : 1 ≤ curve a M p t :=
  le_trans (by nlinarith only [h.large] : 1 ≤ 4*M^2) (h.lower ht).le

theorem upper (ht : t ∈ Icc a b) : curve a M p t ≤ cap M := by
  have hm := h.pos
  have hs : 0 < steep M := by unfold steep; positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add ((sub_le_sub_right ht.2 a).trans h.width)
      (h.value _ ht).2) hs.le)) hs.le

theorem speed (ht : t ∈ Icc a b) :
    ∃ u, HasDerivWithinAt (curve a M p) u (Icc a b) t ∧
      M^2*(e+p t*curve a M p t) ≤ e/2 * u := by
  obtain ⟨v,hd,hr⟩ := h.rises t ht
  have hm := h.pos
  have he := h.step
  have hb := h.one ht
  have hc : 0 < curve a M p t := one_pos.trans_le hb
  have hv : 0 < v := pos_of_mul_pos_right ((h.value _ ht).1.trans_le hr) (by positivity)
  refine ⟨curve a M p t * (steep M*(1+v)),?_,?_⟩
  · have hh := ((((((hasDerivAt_id' t).hasDerivWithinAt (s := Icc a b)).sub_const a).add hd).const_mul
        (steep M)).exp).const_mul (steep M)
    apply hh.congr_deriv
    simp only [curve,Pi.add_apply]
    ring
  have h₁ := mul_le_mul_of_nonneg_left hr hc.le
  have h₂ := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le h.large hb) he.le
  calc
    _ ≤ M^2*(M*curve a M p t*e+curve a M p t*(M*e*v)) :=
      mul_le_mul_of_nonneg_left (add_le_add (by simpa only [one_mul] using h₂)
        (by rw [mul_comm (p t)]; exact h₁)) (sq_nonneg _)
    _ = e/2 * (curve a M p t * (steep M*(1+v))) / 4 := by unfold steep; ring
    _ ≤ _ := div_le_self (by unfold steep; positivity) (by norm_num)

end Growth
end Tracking
end ReturnLaws
