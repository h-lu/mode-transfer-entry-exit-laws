module

public import Statement
public import Proofs.PhysicalChoice

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- Corollary 6.6. Uniform physical first hits and exclusion, with the
same integrated correction and truncation as the linear estimates. -/
theorem gradedExit : GradedExitSpec := by
  intro n g q d k _ K D hf
  obtain ⟨γ,h,ha⟩ := hf.base
  obtain ⟨ρ,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  obtain ⟨l,hl⟩ := H.narrow
  obtain ⟨r,hr⟩ := R.region ha
  obtain ⟨χ,hχ⟩ := (h.weights ha).exists
  refine ⟨l,hl.1,fun _ hi => (R.chart _ hi).mono (hl.2.1.trans H.sub),?_⟩
  intro X hx
  obtain ⟨F⟩ := H.walk (hl.stop hx)
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  filter_upwards [F.inward (hl.stop hx),ScaleLimit.mul_small 4 hr.pos] with δ hu hs
  have hδ := hu.1
  refine ⟨⟨H.r/2,half_pos H.radius,fun _ hi =>
    ⟨F.entry_data hi hδ (hl.stop hx),hl.jet_data hi hδ hx⟩⟩,?_⟩
  intro G u v hG hg j β hβ ζ L ht
  have hb := hf.2.2.2.1.snd.snd.snd.snd.fst
  exact hG.physical_exit hg h.pos hδ.1 hβ ht
    (F.uniform_physical Z hl hx hδ hu.2 ha hχ hr hs hb j hβ)

end ReturnLaws
