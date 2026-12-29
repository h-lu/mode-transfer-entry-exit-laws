module

public import Statement
public import Proofs.EntryData
public import Proofs.UniformTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform expansion of an observable of the terminal displacement -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric
variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ι} {j k m : ℕ} {e t C r τ : ℝ} {a b c : ι → ℝ}
variable {S : Zone ι} {f g f₁ g₁ : Field ι E} {u u₁ : Field ι F}
    {B B₁ : Field ι (E →L[ℝ] F)} {p : Field ι ℝ}

variable {κ : Type} {T : Zone κ} {σ : κ → ι}

theorem Jet.pull (h : Jet S k 0 f) (hs : MapsTo σ T.family S.family) (ht : T.params ⊆ S.params) :
    Jet T k 0 (fun z => f (σ z)) := by
  refine ⟨fun _ hi t hx e he => h.smooth _ (hs hi) t hx e (ht he),fun j hj τ hτ => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound j hj τ hτ
  exact ⟨C,hC,fun _ hi t hx e he => hb _ (hs hi) t hx e (ht he)⟩

omit [NormedSpace ℝ E] in
theorem Bound.pull (h : Bound S f) (hs : MapsTo σ T.family S.family) (ht : T.params ⊆ S.params) :
    Bound T (fun z => f (σ z)) := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,fun _ hi t hx e he => hb _ (hs hi) t hx e (ht he)⟩

theorem Jet.at_start (h : Jet S k 0 f) (hj : j ≤ k) :
    ∃ C > 0, ∀ i ∈ S.family, ∀ e ∈ S.params, ‖iteratedDeriv j (f i 0) e‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound j hj 1 one_pos
  exact ⟨C,hC,fun i hi e he => by
    simpa only [mul_zero,Real.exp_zero,mul_one,nth] using hb i hi 0 le_rfl e he⟩

theorem Jet.taylor (h : Jet S (k+1) 0 f) (hs : Icc 0 r ⊆ S.params) :
    ∃ C > 0, ∀ e ∈ Ioc 0 r, ∀ i ∈ S.family,
      ‖f i 0 e - trunc k (fun j => coeff j (f i 0)) e‖ ≤ C*e^(k+1) := by
  obtain ⟨C,hC,hb⟩ := h.at_start le_rfl
  refine ⟨C,hC,fun e he i hi => trunc_remainder he.1 hC.le ?_ ?_⟩
  · exact fun t ht => h.smooth _ hi 0 le_rfl _ (hs (Icc_subset_Icc_right he.2 ht))
  exact fun t ht => hb _ hi t (hs (Icc_subset_Icc_right he.2 ht))

theorem trunc_one {f : ℝ → E} (h : ContDiffAt ℝ ∞ f 0) (e : ℝ) :
    trunc 1 (fun j => coeff j f) e = f 0 + e • deriv f 0 := by
  have hc : coeff 1 f = deriv f 0 := by
    rw [coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
      (h.of_le (by simp)) self_mem_Ici]
    simp
  simp [trunc,Finset.sum_range_succ,hc]

theorem Jet.second (h : Jet S 2 0 f) (hs : Icc 0 r ⊆ S.params) :
    ∃ C > 0, ∀ e ∈ Ioc 0 r, ∀ i ∈ S.family,
      ‖f i 0 e - f i 0 0 - e • deriv (f i 0) 0‖ ≤ C*e^2 := by
  obtain ⟨C,hC,hb⟩ := h.taylor hs
  refine ⟨C,hC,fun e he i hi => ?_⟩
  rw [sub_sub,← trunc_one (h.smooth i hi 0 le_rfl 0
    (hs (left_mem_Icc.mpr (he.1.le.trans he.2)))) e]
  exact hb e he i hi

theorem Jet.first_order (h : Jet S 1 0 f) (hs : Icc 0 r ⊆ S.params) :
    ∃ C > 0, ∀ e ∈ Ioc 0 r, ∀ i ∈ S.family, ‖f i 0 e - f i 0 0‖ ≤ C*e := by
  obtain ⟨C,hC,hb⟩ := h.taylor hs
  exact ⟨C,hC,fun e he i hi => by simpa [trunc] using hb e he i hi⟩

end Layer
end ReturnLaws
