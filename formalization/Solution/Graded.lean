module

public import Statement
public import Proofs.Valid
public import Proofs.GradePrecision

@[expose] public section
noncomputable section

namespace ReturnLaws

/-- Localization of the limiting spectral hypotheses and validity of the
full moving-frame changes through every fixed finite order. -/
theorem localReduction : LocalSpec := by
  intro n g q k G a b h
  exact ⟨h.short,fun hs => hs.valid⟩


open Filter

/-- The physical bound and clipped estimate use the same ordered choices of
outer cut and bump. No nonvanishing assumption on the tested entry is used. -/
theorem gradedTransfer : GradedSpec := by
  intro n g q k _ G a b hs h hh ζ L hr
  obtain ⟨M,hm,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and (hs.corridor hh hr)).exists
  filter_upwards [hs.precision hh hr,ht] with R₀ ha hR
  refine ⟨ha.1,ha.2.1,?_⟩
  filter_upwards [ha.2.2,hR] with C₀ hp hC
  obtain ⟨C,hc,hS⟩ := ((eventually_gt_atTop (0:ℝ)).and hC).exists
  obtain ⟨A,hA,hf⟩ := Graded.physical_estimates hh hr hm hc hS
  refine ⟨hp.1,⟨A,hA,1,one_pos,?_⟩,hp.2⟩
  simpa only [one_mul] using hf

end ReturnLaws
