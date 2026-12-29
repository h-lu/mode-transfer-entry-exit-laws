module

public import Statement
public import Proofs.PassageStop

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth signed extensions used only for parameter differentiation -/

namespace Stop
variable {ρ : ℝ} {X : ℝ → ℝ}

/-- Auxiliary extension to negative arguments for using ordinary derivatives.
On the physical half-line this is exactly the supplied stop. -/
def reflect (X : ℝ → ℝ) (ρ t : ℝ) : ℝ := if 0 ≤ t then X t else -cutoff ρ (-t)

theorem pos_arg (X : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : reflect X ρ t = X t := ite_eq_left ht

theorem reflect_bound (hρ : 0 < ρ) (hx : Stop X ρ) (t : ℝ) :
    |reflect X ρ t| ≤ ρ := by
  by_cases ht : 0 ≤ t
  · rw [pos_arg X ht,abs_of_nonneg (hx.2.1 ht).1]
    exact (hx.2.1 ht).2
  have hh := (make hρ).2.1 (show -t ∈ Ici 0 from neg_nonneg.mpr (le_of_not_ge ht))
  rw [reflect,ite_eq_right ht,abs_neg,abs_of_nonneg hh.1]
  exact hh.2

theorem reflect_cd (hρ : 0 < ρ) (hx : Stop X ρ) : ContDiff ℝ ∞ (reflect X ρ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have hc : ContDiff ℝ ∞ (fun t => -cutoff ρ (-t)) :=
      ((cutoff_cd ρ).comp contDiff_id.neg).neg
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with u hu
    exact ite_eq_right (not_le.mpr hu)
  · obtain ⟨l,hl,he⟩ := hx.2.2.1
    obtain ⟨r,hr,hh⟩ := (make hρ).2.2.1
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hl] with u hu
    rcases le_total 0 u with h|h
    · exact (pos_arg X h).trans (he ⟨h,hu.2.le⟩)
    rcases h.eq_or_lt with rfl|ht
    · exact (pos_arg X le_rfl).trans hx.zero
    have he' : cutoff ρ (-u) = -u := hh ⟨neg_nonneg.mpr h,neg_le.mpr hu.1.le⟩
    rw [reflect,ite_eq_right ht.not_ge,he',neg_neg,id]
  obtain ⟨U,hU,hs,hd⟩ := hx.1
  apply (hd.contDiffAt (hU.mem_nhds (hs ht.le))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact pos_arg X hu.le

theorem reflect_jet (hρ : 0 < ρ) (hx : Stop X ρ) (j : ℕ) :
    ∃ C > 0, ∀ x, ‖iteratedDeriv j (reflect X ρ) x‖ ≤ C := by
  obtain ⟨z,hz⟩ := hx.2.2.2
  obtain ⟨T,hT⟩ := eventually_atTop.1 hz
  have hc := (reflect_cd hρ hx).continuous_iteratedDeriv j (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-ρ) (max 0 T)) hc.continuousOn
  refine ⟨1+‖z‖+|C|,by positivity,fun t => ?_⟩
  by_cases hl : t < -ρ
  · have h₀ : reflect X ρ =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hl] with s hs
      rw [reflect,ite_eq_right (not_le.mpr (hs.trans (neg_lt_zero.mpr hρ))),
        cutoff_zero hρ (le_neg.mpr hs.le),neg_zero]
    rw [h₀.iteratedDeriv_eq,iteratedDeriv_const,ite_self,norm_zero]
    positivity
  by_cases hu : max 0 T < t
  · have h₀ : reflect X ρ =ᶠ[𝓝 t] (fun _ => z) := by
      filter_upwards [lt_mem_nhds hu] with s hs
      exact (pos_arg X ((le_max_left _ _).trans hs.le)).trans (hT _ ((le_max_right _ _).trans hs.le))
    rw [h₀.iteratedDeriv_eq,iteratedDeriv_const]
    split
    · linarith only [abs_nonneg C]
    rw [norm_zero]
    positivity
  exact (hC t ⟨le_of_not_gt hl,le_of_not_gt hu⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))

theorem reflect_lipschitz (hρ : 0 < ρ) (hx : Stop X ρ) :
    ∃ K, LipschitzWith K (reflect X ρ) := by
  obtain ⟨C,hC,h⟩ := reflect_jet hρ hx 1
  refine ⟨⟨C,hC.le⟩,lipschitzWith_of_nnNorm_deriv_le
    ((reflect_cd hρ hx).differentiable (by simp)) (fun x => ?_)⟩
  change ‖deriv (reflect X ρ) x‖ ≤ C
  simpa only [iteratedDeriv_one] using h x

end Stop
end ReturnLaws
