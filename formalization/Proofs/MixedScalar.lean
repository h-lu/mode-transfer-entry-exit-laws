module

public import Statement
public import Proofs.MixedLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The continuous subtraction before multiplication by any normalization -/

set_option synthInstance.maxHeartbeats 180000

theorem Small.locally {A : ℝ → Prop} (h : Small A) :
    Small fun e => ∀ᶠ t in 𝓝 e, A t := by
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with e he
  exact mem_of_superset (isOpen_Ioo.mem_nhds he) hs

namespace Passage
open Metric
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
  {i : Vec q} {e δ ρ γ r M ξ : ℝ}
  {X : ℝ → ℝ} {χ : ℝ}

def rawAmp (P : Passage n d m) (δ χ e : ℝ) :=
  P.l P.u ((P.incoming δ e).y P.u - (P.reference δ e χ).2 P.u)

theorem amp_raw (P : Passage n d m) (δ e χ : ℝ) :
    P.amp δ e χ = Real.exp (-P.action e P.u/e) * P.rawAmp δ χ e := rfl

namespace Plant.Gauge.Walk
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)
include Z

theorem raw_cont (hi : i ∈ K) (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ) :
    Small fun e => (D i).Travels δ e (D i).u ((D i).incoming δ e) ∧
      ContinuousAt ((D i).rawAmp δ χ) e := by
  obtain ⟨T⟩ := R.shooting i
  obtain ⟨ξ,h⟩ := (F.boxes Z hr hx hδ hd ha hχ).exists
  obtain ⟨M,hm⟩ := h.exists
  have hb : Small fun e => R.EndBox i δ e χ (slack ξ e) M := hm.mono fun _ he => he i hi
  have hz : Small fun e => Recognized Z i δ e :=
    (F.selected_incoming Z hr hx hδ hd).mono fun _ he => he i hi
  filter_upwards [hb.locally,hz.locally,ScaleLimit.pos] with e he hu hp
  exact ⟨hu.self_of_nhds.2.1, ((D i).l (D i).u).continuous.continuousAt.comp
    ((incoming_cont hi hp hu).2.sub (T.reference_cont he hu))⟩

end Plant.Gauge.Walk
end Passage
end ReturnLaws
