module

public import Statement
public import Proofs.ResonanceSelect
public import Proofs.ResonanceWeight
public import Proofs.PhysicalFamily

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- Corollary 7.5. The vanishing amplitude and all prescribed limiting
hits use the signed normalization and the given terminal observation point. -/
theorem resonanceZeros : ResonanceSpec := by
  intro n d k m P hf
  obtain ⟨γ,h,ha⟩ := hf.base
  obtain ⟨ρ,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  obtain ⟨l,hl⟩ := H.narrow
  obtain ⟨r,hr⟩ := R.region ha
  have hi : (0 : Vec 0) ∈ ({0} : Set (Vec 0)) := rfl
  refine ⟨l,hl.1,(R.chart _ hi).mono (hl.2.1.trans H.sub),?_⟩
  intro X hx
  obtain ⟨F⟩ := H.walk (hl.stop hx)
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  filter_upwards [F.inward (hl.stop hx),ScaleLimit.mul_small 4 hr.pos] with δ hu hs
  have hδ := hu.1
  refine ⟨⟨H.r/2,half_pos H.radius,F.entry_data hi hδ (hl.stop hx)⟩,
    hl.jet_data hi hδ hx,?_⟩
  intro G hA hG hn ho χ hχ hc
  obtain ⟨j,β,hβ,hj⟩ := ho
  obtain ⟨c,hc,hb⟩ := hc
  obtain ⟨η,hη,hL,hU⟩ := Passage.weight_room hχ hc hb
  obtain ⟨C,hC,ξ,hξ,hupper⟩ := F.mixed_data Z hl hx hδ hu.2 ha hU
  obtain ⟨L,_,N,_,hlower⟩ := F.mixed_data Z hl hx hδ hu.2 ha hL
  obtain ⟨M,_,μ,hμ,B,_,U,_,D,hD,τ,_,hd⟩ :=
    F.uniform_physical Z hl hx hδ hu.2 ha hL hr hs continuousOn_const j hβ
  have hp : Small fun e => P.PhysicalData X δ e γ (χ-η) j β M μ B U D τ :=
    hd.mono fun _ he => he _ hi hj
  obtain ⟨_,h₀⟩ := hp.exists
  have ht := hG.mixed_transfer hA (ha _ hi) h.pos h₀.base
    (fun _ hε => (h.norms hε).mono fun _ he => he _ hi) hη
    (hlower.mono fun _ he => he _ hi) (hupper.mono fun _ he => he _ hi)
  exact hG.realize (hG.alternates hA hn h.pos hδ.1 hβ hμ hD hp)
    (hp.mono fun _ he => he.toHitControl) (F.raw_cont Z hi hl hx hδ hu.2 ha hL) hC hξ ht

end ReturnLaws
