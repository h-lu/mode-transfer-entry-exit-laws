module

public import Statement
public import Proofs.FeedHeight
public import Proofs.EntryFrozen
public import Proofs.EntryData

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- The incoming nonlinear path, its signed finite-order matching law and
the two normalized contact tests with the physical height comparison. -/
theorem joinedHeight : BridgeSpec := by
  intro n d m P hp
  obtain ⟨γ,h⟩ := hp.base
  obtain ⟨ρ,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  obtain ⟨r,hr⟩ := H.narrow
  have hi : (0 : Vec 0) ∈ ({0} : Set (Vec 0)) := rfl
  refine ⟨r,hr.1,(R.chart _ hi).mono (hr.2.1.trans H.sub),?_⟩
  intro X hx
  obtain ⟨l,hl⟩ := h.short hx
  obtain ⟨C,hC,hf⟩ := h.frozen_data
  obtain ⟨F⟩ := H.walk (hr.stop hx)
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  refine ⟨⟨l,hl _ hi⟩,C,hC,?_⟩
  filter_upwards [hf,F.inward (hr.stop hx)] with δ h₀ hd
  have hδ := hd.1
  refine ⟨h₀ _ hi,⟨_,half_pos H.radius,F.entry_data hi hδ (hr.stop hx)⟩,
    hr.jet_data hi hδ hx,?_,?_,?_⟩
  · obtain ⟨C,hC,ξ,hξ,ht⟩ := F.arrival hr hx hδ hd.2
    exact ⟨C,hC,ξ,hξ,ht.mono fun _ he => he _ hi⟩
  · intro l hs
    obtain ⟨C,hC,ξ,hξ,ht⟩ := F.through Z hr hx hδ hd.2 (l := l) (fun _ _ => hs)
    exact ⟨F.projected Z hr hi hx hδ hd.2 hs,C,hC,ξ,hξ,ht.mono fun _ he => he _ hi⟩
  intro j ho
  have hm := F.incoming_match hr hi hx hδ hd.2 ho
  exact ⟨hm,fun _ _ hb ht => h.incoming_height hi hδ.1 hm hb ht⟩

end ReturnLaws
