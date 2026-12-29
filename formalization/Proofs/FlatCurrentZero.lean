module

public import Statement
public import Proofs.ReturnGeometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The current action has an interior zero near the unperturbed one -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

namespace Ramp
variable (h : P.Ramp δ e M)
include h

theorem action_slope (ha : P.Admissible γ) (hr : P.Rate e η)
    (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) (hh : s ≤ t) :
    t-s ≤ M*(P.action e t-P.action e s) := by
  have hs' : Icc s t ⊆ Icc P.u P.v := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn P.lam (Icc s t) :=
    hr.cont.mono (fun _ hx => (ha.entry.finish (hs' hx)).1)
  have hx := intervalIntegral.integral_mono_on (μ := volume) hh
    (f := fun _ => (1:ℝ)) (g := fun x => M*P.lam x)
    intervalIntegrable_const ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hh)
    (fun x hx => (h.base x (hs' hx)).1)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul,
    ← h.diff _ hs _ ht] at hx
  exact hx

theorem action_limit (ha : P.Admissible γ) (hr : P.Rate e η) :
    Limited (P.action e) P.u P.v M := by
  intro t ht
  exact ⟨_,hr.final_deriv ha.entry ht,(Real.norm_eq_abs _).trans_le (h.base _ ht).2⟩

theorem current_zero (ha : P.Admissible γ) (hr : P.Rate e η)
    (hl : M*η < P.b-P.u) (hu : M*η < P.v-P.b) :
    ∃ b ∈ Ioo P.u P.v, P.action e b = 0 ∧
      (∀ x ∈ Icc P.u P.v, P.action e x = 0 → x = b) ∧ |b-P.b| ≤ M*η := by
  have hm : StrictMonoOn (P.action e) (Icc P.u P.v) := by
    intro x hx t ht hh
    exact sub_pos.mp (pos_of_mul_pos_right ((sub_pos.mpr hh).trans_le
      (h.action_slope ha hr hx ht hh.le)) h.pos.le)
  have he := hr.action_close (ha.entry.finish ha.b_mem).1
  rw [ha.vanish,sub_zero] at he
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp he).1 h.pos.le
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp he).2 h.pos.le
  have hn : P.action e P.u < 0 := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    linarith only [h.action_slope ha hr ha.u_mem ha.b_mem ha.ub.le,h₁,hl]
  have hp : 0 < P.action e P.v := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    linarith only [h.action_slope ha hr ha.b_mem ha.v_mem ha.bv.le,h₀,hu]
  have hc : ContinuousOn (P.action e) (Icc P.u P.v) :=
    fun _ ht => (hr.final_deriv ha.entry ht).continuousWithinAt
  obtain ⟨b,hb,hz⟩ := intermediate_value_Icc ha.uv.le hc (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,hp.le⟩)
  refine ⟨b,⟨hb.1.lt_of_ne (fun hh => hn.ne (hh.symm ▸ hz)),
    hb.2.lt_of_ne (fun hh => hp.ne' (hh ▸ hz))⟩,hz,
    fun _ ht ht' => hm.injOn ht hb (ht'.trans hz.symm),?_⟩
  rcases le_total P.b b with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have ht := h.action_slope ha hr ha.b_mem hb hh
    rw [hz] at ht
    linarith only [ht,h₀]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh)]
  have ht := h.action_slope ha hr hb ha.b_mem hh
  rw [hz] at ht
  linarith only [ht,h₁]

end Ramp

end Passage
end ReturnLaws
