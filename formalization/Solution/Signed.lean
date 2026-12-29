module

public import Statement
public import Proofs.CornerAbsolute
public import Proofs.SignedRelative
public import Proofs.SignedAngle
public import Proofs.SignedRoots
public import Proofs.SignedGrowth

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- Lemma 7.1, including the quadrature, signed action and uniform physical estimates. -/
theorem signedAction : SignedActionSpec := by
  intro n k m G a b hc
  exact ⟨hc.all_roots,hc.actions,fun _ hh => hc.physical hh⟩

/-- Construction 7.2 and Theorem 7.3. The absolute error applies at
every phase, and the relative constant is independent of the sparse set. -/
theorem signedMap : SignedSpec := by
  intro n k m G a b hc
  refine ⟨hc.has_choice,fun _ hn hw => hc.phase_law hn hw,?_⟩
  intro ws hw h hh
  exact ⟨hc.actual hw hh,fun _ hb => hc.relative hw hh hb⟩

/-- Corollary 7.4. Exact homogeneity fixes the amplitude and phase.
The absolute estimate includes phases with zero cosine. -/
theorem constantPhase : ConstantPhaseSpec := by
  intro n k m G a b hc hf
  exact ⟨hc.cplus_positive,fun _ hh => hc.constant_phase hf hh⟩

end ReturnLaws
