module

public import Statement
public import Proofs.LayerExchange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Passing all derivatives through a half-line integral -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ → E} {p : ℝ → E} {s t e : ℝ} {j k : ℕ}
variable {U : Set ℝ} {b : ℝ}


/-- Sufficient data on an open parameter set, with no extension condition
at the upper end of the time integral. -/
structure Controlled (f : ℝ → ℝ → E) (U : Set ℝ) : Prop where
  opened : IsOpen U
  smooth : ∀ e ∈ U, ∀ t ≥ 0, ContDiffAt ℝ ∞ (fun x => f x t) e
  cont : ∀ j, ∀ e ∈ U, ContinuousOn (variation j f e) (Ici 0)
  major : ∀ j, ∃ d > 0, ∃ C > 0, ∀ t ≥ 0, ∀ e ∈ U, ‖variation j f e t‖ ≤ C*Real.exp (-d*t)

def integralJet (f : ℝ → ℝ → E) (b : ℝ) (j : ℕ) (e : ℝ) :=
  ∫ t in Ici b, variation j f e t

theorem integralJet_zero (f : ℝ → ℝ → E) (b : ℝ) :
    integralJet f b 0 = fun e => ∫ t in Ici b, f e t := by
  funext e
  rw [integralJet,variation_zero]

namespace Controlled
variable (h : Controlled f U)
include h

theorem integrable_on (hb : 0 ≤ b) (he : e ∈ U) (j : ℕ) :
    IntegrableOn (variation j f e) (Ici b) := by
  obtain ⟨d,hd,C,_,hh⟩ := h.major j
  exact Layer.integrable hd ((h.cont _ _ he).mono (Ici_subset_Ici.mpr hb))
    (fun _ ht => hh _ (hb.trans ht) _ he)

theorem derivative (hb : 0 ≤ b) (he : e ∈ U) (j : ℕ) :
    HasDerivAt (integralJet f b j) (integralJet f b (j+1) e) e := by
  obtain ⟨d,hd,C,_,hh⟩ := h.major (j+1)
  have hd' (x) (hx : x ∈ U) (t) (ht : 0 ≤ t) :
      HasDerivAt (fun x => variation j f x t) (variation (j+1) f x t) x := by
    have ha := h.smooth x hx t ht
    have hw : ContDiffAt ℝ ∞ (iteratedDeriv j (fun y => f y t)) x := by
      clear hh
      induction j with
      | zero => rwa [iteratedDeriv_zero]
      | succ j ih => rw [iteratedDeriv_succ]; exact cd_deriv ih (by simp)
    simp only [variation,iteratedDeriv_succ]
    exact (hw.differentiableAt (by simp)).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := variation j f) (F' := variation (j+1) f) (h.opened.mem_nhds he)
    ((eventually_mem_set.mpr (h.opened.mem_nhds he)).mono fun _ hx =>
      (h.integrable_on hb hx j).aestronglyMeasurable) (h.integrable_on hb he j)
    (h.integrable_on hb he (j+1)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht => hh t (hb.trans ht))
    (exp_integrable hd b C)
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht x hx => hd' x hx t (hb.trans ht))).2

theorem smooth_integral (hb : 0 ≤ b) (j : ℕ) : ContDiffOn ℝ ∞ (integralJet f b j) U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing j with
  | zero =>
    simpa using (continuousOn_of_forall_continuousAt
      (f := integralJet f b j) (s := U) (fun _ he => (h.derivative hb he j).continuousAt))
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen h.opened]
    exact ⟨fun _ he => (h.derivative hb he j).differentiableAt.differentiableWithinAt,
      by simp,(ih (j+1)).congr fun _ he => (h.derivative hb he j).deriv⟩

theorem pass (hb : 0 ≤ b) (j : ℕ) :
    EqOn (iteratedDeriv j (fun e => ∫ t in Ici b, f e t)) (integralJet f b j) U := by
  induction j with
  | zero => rw [iteratedDeriv_zero,integralJet_zero]; exact eqOn_refl _ _
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro x hx
    have hh : iteratedDeriv j (fun e => ∫ t in Ici b, f e t) =ᶠ[𝓝 x] integralJet f b j :=
      (eventually_mem_set.mpr (h.opened.mem_nhds hx)).mono fun _ he => ih he
    exact hh.deriv_eq.trans (h.derivative hb hx j).deriv

theorem cd (hb : 0 ≤ b) :
    ContDiffOn ℝ ∞ (fun e => ∫ t in Ici b, f e t) U := by
  simpa only [integralJet_zero] using h.smooth_integral hb 0

end Controlled

end Layer
end ReturnLaws
