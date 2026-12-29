module

public import Statement
public import Proofs.GraphTrack
public import Proofs.LateBuild
public import Proofs.ClockHigher

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ReturnLaws

/-- Lemma 9.3 with both shooting experiments and a single graph for the whole height family. -/
theorem invariantGraph : GraphSpec := by
  intro s D fromU h
  filter_upwards [Graph.prepared h] with T ht
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2] with δ hd
  obtain ⟨G,r,K,L,H,R,ρ,B,J,hp⟩ := hd
  exact ⟨G,R,hp.local_graph⟩

/-- Theorem 9.4 on the full observation interval, for both shooting sections. -/
theorem lateReturn : LateSpec := by
  intro s D fromU h hc hn
  obtain ⟨G,hg⟩ := Graph.exist_germ h
  obtain ⟨r,hr⟩ := (hg.layouts hc).exists
  filter_upwards [hr] with T ht
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2] with δ hd
  exact ⟨G,r,hd.localGraph,hd.late hn⟩

/-- Corollaries 9.5 and 9.6, including both limits in the higher-degree clock law. -/
theorem exitClock : ClockSpec := by
  intro s D fromU hd hc P hp
  obtain ⟨G,r,R,Q,hh⟩ := Timer.settings hp hd hc
  filter_upwards [hh] with T ht
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2] with δ hv
  exact ⟨G,r,hv.layout.localGraph,hv.law⟩

end ReturnLaws
