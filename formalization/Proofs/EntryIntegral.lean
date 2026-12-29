module

public import Statement
public import Proofs.EntryMetric

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exponential envelopes, tails and convergent displacements -/

namespace Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : ℝ → E} {a b t d C : ℝ}

theorem exp_integrable (hd : 0 < d) (a C : ℝ) :
    IntegrableOn (fun t : ℝ => C * Real.exp (-d*t)) (Ici a) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) a).const_mul C)

theorem exp_integral (hd : 0 < d) (a C : ℝ) :
    (∫ t in Ici a, C * Real.exp (-d*t)) = C / d * Real.exp (-d*a) := by
  rw [integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hd)]
  ring

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem integrable (hd : 0 < d) (hc : ContinuousOn f (Ici a))
    (hh : ∀ t ≥ a, ‖f t‖ ≤ C * Real.exp (-d*t)) : IntegrableOn f (Ici a) :=
  (exp_integrable hd a C).mono' (hc.aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht => hh t ht)

omit [CompleteSpace E] in
theorem tail (hd : 0 < d) (hh : ∀ t ≥ a, ‖f t‖ ≤ C * Real.exp (-d*t)) :
    ‖∫ t in Ici a, f t‖ ≤ C/d * Real.exp (-d*a) := by
  rw [← exp_integral hd]
  exact norm_integral_le_of_norm_le (exp_integrable hd a C)
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht => hh t ht)

theorem limit (hf : ∀ t ≥ a, HasDerivAt f (g t) t) (hi : IntegrableOn g (Ici a)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    ∀ x ≥ a, (∫ t in Ici x, g t) = limUnder atTop f - f x := by
  have ht := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun _ h => hf _ (Ioi_subset_Ici_self h)) ((integrableOn_Ici_iff_integrableOn_Ioi).mp hi)
  refine ⟨ht,fun x hx => ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ h => hf _ (hx.trans h))
    (hi.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hx))) ht

theorem step (hab : a ≤ b) (hd : 0 < d) (hC : 0 ≤ C)
    (hc : ContinuousOn g (Icc a b)) (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hh : ∀ t ∈ Icc a b, ‖g t‖ ≤ C * Real.exp (-d*t)) :
    ‖f b - f a‖ ≤ C/d * Real.exp (-d*a) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hab] : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t)
    (hc.intervalIntegrable_of_Icc hab),intervalIntegral.integral_of_le hab,← exp_integral hd]
  have hs : Ioc a b ⊆ Ici a := fun _ ht => ht.1.le
  have hi := exp_integrable hd a C
  exact (norm_integral_le_of_norm_le (hi.mono_set hs)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hh t (Ioc_subset_Icc_self ht))).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun _ => mul_nonneg hC (Real.exp_pos _).le)
        (Eventually.of_forall fun _ => @hs _))

theorem drift (ht : 0 ≤ t) (hd : 0 < d) (hC : 0 ≤ C)
    (hc : ContinuousOn g (Icc 0 t)) (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s)
    (hh : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ C * Real.exp (-d*s)) :
    ‖f t - f 0‖ ≤ C/d := by
  simpa only [mul_zero,Real.exp_zero,mul_one] using step ht hd hC hc hf hh

end Layer
end ReturnLaws
