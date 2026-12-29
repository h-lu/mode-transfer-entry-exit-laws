module

public import Statement
public import Proofs.ShotSigns
public import Proofs.MassTune

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-- Lemma 9.1 for the local ray and the shot from u in Corollary 9.6. -/
theorem nonlinearEntry : ConeSpec := by
  intro s D fromU h
  filter_upwards [Shot.experiments h] with T hT
  refine ⟨hT.1,hT.2.1,?_⟩
  filter_upwards [hT.2.2] with δ hδ
  obtain ⟨r,K,L,H,hs⟩ := hδ
  exact ⟨hs.equipped.stage.allowance,hs.equipped.cones,hs.signs⟩

/-- Theorem 9.2 for both prescribed experiments, including Corollary 9.6. -/
theorem nonlinearMass : MassSpec := by
  intro s D fromU h hc
  filter_upwards [Shot.setups h hc] with T hT
  refine ⟨hT.1,hT.2.1,?_⟩
  filter_upwards [hT.2.2] with δ hδ
  obtain ⟨r,K,L,H,B,hs⟩ := hδ
  exact hs.law

end ReturnLaws
