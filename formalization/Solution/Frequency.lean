module

public import Statement
public import Proofs.PlaneHit
public import Proofs.FrequencyFixed
public import Proofs.ZeroLimits

@[expose] public section
noncomputable section

namespace ReturnLaws

/-- Lemma 5.3. The first return is to radius one from the entrance at −3. -/
theorem terminalPlanes : Oscillator.TestSpec :=
  Oscillator.physical_terminal_planes

/-- Theorem 5.2. The two complex contributions use a common absolute error scale. -/
theorem frequencySelection : Oscillator.FrequencySpec :=
  fun _ h => ⟨h.uniform, h.selection, fun _ hv => h.fixed hv⟩

/-- Corollary 5.4. All small-parameter zeros, the return boundary and limiting exits. -/
theorem complexZeros : Oscillator.ZeroSpec :=
  Oscillator.Atlas.zero_of_limits Oscillator.Atlas.limits

end ReturnLaws
