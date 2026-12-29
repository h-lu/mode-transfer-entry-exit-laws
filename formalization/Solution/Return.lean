module

public import Statement
public import Proofs.WeakPassage
public import Proofs.ReturnFamily
public import Proofs.EntryFrozen

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- Theorem 2.5, including both end layers, the exact signed residual,
the physical first hit and the varying-family product replacement. -/
theorem firstReturn : ReturnSpec := by
  intro n d m q K D hf h₀ hc hm
  obtain ⟨γ,h,ha⟩ := hf.base
  obtain ⟨ρ,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  obtain ⟨l,hl⟩ := H.narrow
  obtain ⟨r,hr⟩ := R.region ha
  obtain ⟨M,hM⟩ := hr.size
  obtain ⟨C,hC,hh⟩ := h.frozen_data
  refine ⟨h.weights ha,h.incident_nonzero,l,hl.1,
    fun _ hi => (R.chart _ hi).mono (hl.2.1.trans H.sub),?_⟩
  intro X hx
  obtain ⟨F⟩ := H.walk (hl.stop hx)
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  refine ⟨h.short hx,max C (4*M^2),lt_max_of_lt_left hC,?_⟩
  filter_upwards [hh,F.inward (hl.stop hx),ScaleLimit.mul_small 4 hr.pos] with δ hd hu hs
  have hδ := hu.1
  have ht : 2*δ < r := by linarith only [hδ.1,hs]
  refine ⟨⟨H.r/2,half_pos H.radius,fun i hi => ?_⟩,
    fun _ hy => F.independent hδ (hl.stop hx) (hl.stop hy),
    fun _ hχ => F.fixed_return Z hl hx hδ hu.2 ha hχ hr hs hc hm⟩
  exact ⟨(hd i hi).mono (le_max_left ..),hM.exit hδ.1 ht hi (le_max_right ..),
    hM.smooth hδ.1 ht hi,hM.integral hδ.1 ht hi,F.entry_data hi hδ (hl.stop hx)⟩

/-- Weak incidence, including the all-orders case and the distinct
polynomial-growth criterion in Corollary 3.7. -/
theorem finiteEntrance : WeakSpec := by
  intro n d m P hf
  obtain ⟨γ,h,ha⟩ := hf.base
  obtain ⟨ρ,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  obtain ⟨l,hl⟩ := H.narrow
  obtain ⟨r,hr⟩ := R.region ha
  have hi : (0 : Vec 0) ∈ ({0} : Set (Vec 0)) := rfl
  refine ⟨?_,l,hl.1,(R.chart _ hi).mono (hl.2.1.trans H.sub),?_⟩
  · filter_upwards [h.weights ha] with χ hh
    obtain ⟨_,c,hc,hw⟩ := hh
    exact ⟨c,hc,hw _ hi⟩
  intro X hx
  obtain ⟨a,hs⟩ := h.short hx
  obtain ⟨C,hC,hh⟩ := h.frozen_data
  obtain ⟨F⟩ := H.walk (hl.stop hx)
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  refine ⟨⟨a,hs _ hi⟩,C,hC,?_⟩
  filter_upwards [hh,F.inward (hl.stop hx),ScaleLimit.mul_small 4 hr.pos] with δ hd hu hδr
  have hδ := hu.1
  refine ⟨hd _ hi,⟨_,half_pos H.radius,F.entry_data hi hδ (hl.stop hx)⟩,
    hl.jet_data hi hδ hx,fun _ ht => hl.incident_same hi hδ hx ht,
    F.entrance_laws Z hl hx hδ hu.2 hi,?_,?_⟩
  · intro a₀ h₀
    obtain ⟨N,hN,ξ,hξ,ht⟩ := F.through Z hl hx hδ hu.2 (l := a₀) (fun _ _ => h₀)
    exact ⟨F.projected Z hl hi hx hδ hu.2 h₀,N,hN,ξ,hξ,ht.mono fun _ he => he _ hi⟩
  rintro χ hχ ⟨c,hc,hb⟩
  have hw : Weight ({0} : Set (Vec 0)) (fun _ => P) χ := ⟨hχ,c,hc,fun _ _ => hb⟩
  obtain ⟨N,hN,ξ,hξ,ht⟩ := F.mixed_data Z hl hx hδ hu.2 ha hw
  exact ⟨⟨N,hN,ξ,hξ,ht.mono fun _ he => he _ hi⟩,
    F.singleton_weak Z hl hx hδ hu.2 (ha _ hi) hw hr hδr⟩

end ReturnLaws
