module

public import Statement
public import Proofs.SmoothLaw

@[expose] public section
noncomputable section

namespace ReturnLaws
open Oscillator.Prescribe

/-- Proposition 5.5. The same right jet permits the entire closed range of
limiting return sections, as well as strict nonreturn. -/
theorem smoothFrequency : Oscillator.SmoothSpec :=
  ⟨fun _ h _ ht => smooth_lower h ht, fun _ hb => construct hb, no_hit⟩

end ReturnLaws
