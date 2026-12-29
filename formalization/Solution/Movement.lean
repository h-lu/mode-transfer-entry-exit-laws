module

public import Statement
public import Proofs.MotionLaw

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- Equation (7.13), its sign consequences, and the logarithmic delay
for the pure fourth-order chain with nonzero order-zero incidence. -/
theorem nonresonantMotion : MotionSpec := by
  intro n d k m P hf
  obtain ⟨γ,h,ha⟩ := hf.base
  obtain ⟨ρ,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  obtain ⟨l,hl⟩ := H.narrow
  obtain ⟨r,hr⟩ := R.region ha
  obtain ⟨χ,hχ⟩ := (h.weights ha).exists
  have hi : (0 : Vec 0) ∈ ({0} : Set (Vec 0)) := rfl
  refine ⟨l,hl.1,(R.chart _ hi).mono (hl.2.1.trans H.sub),?_⟩
  intro X hx
  obtain ⟨F⟩ := H.walk (hl.stop hx)
  obtain ⟨Z⟩ := R.forward contDiff_id LipschitzWith.id
  filter_upwards [F.inward (hl.stop hx),ScaleLimit.mul_small 4 hr.pos] with δ hu hs
  have hδ := hu.1
  refine ⟨⟨H.r/2,half_pos H.radius,F.entry_data hi hδ (hl.stop hx)⟩,
    hl.jet_data hi hδ hx,?_⟩
  intro G hA hG j hj W β hβ
  obtain ⟨η,hη,ho⟩ := hj
  exact hG.motion hA h.pos hδ.1 hη ho (F.uniform_physical Z hl hx hδ hu.2 ha hχ hr hs
    continuousOn_const j hη) W hβ

end ReturnLaws
