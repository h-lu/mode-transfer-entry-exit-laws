module

public import Statement
public import Proofs.PassageRegion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniformity of the reduced flow over the supplied family of orbits -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Metric

theorem compact_radius {E Y : Type} [NormedAddCommGroup E] [TopologicalSpace Y]
    {V : Set Y} {P : Y → E → Prop} (hc : IsCompact V)
    (h : ∀ y ∈ V, ∀ᶠ z in 𝓝[V ×ˢ (univ : Set E)] (y,0), P z.1 z.2) :
    ∃ r > 0, ∀ y ∈ V, ∀ x : E, ‖x‖ ≤ r → P y x := by
  have ha : ∀ᶠ x in 𝓝 (0:E), ∀ y ∈ V, y ∈ V → P y x := by
    apply compact_filter hc (P := fun x y => y ∈ V → P y x)
    intro y hy
    rw [← nhds_prod_eq]
    have ht : Tendsto Prod.swap (𝓝 ((0:E),y)) (𝓝 (y,0)) := continuous_swap.continuousAt
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (h _ hy))] with z hz
    exact fun hv => hz ⟨hv,mem_univ _⟩
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.eventually_iff.mp ha
  exact ⟨r,hr,fun y hy x hx => hh (by simpa using hx : x ∈ closedBall 0 r) _ hy hy⟩

namespace Base
variable (h : Base K D γ)
include h

theorem local_atlas (hi : i ∈ K) :
    ∃ F : Atlas K D, F.ready i (D i).v (D i).w₀ 0 := by
  obtain ⟨R⟩ := h.fields.region
  let V := Icc (D i).a (D i).v
  let f := fun x => onAxis D (i,x)
  have hz : ContinuousOn (D i).z₀ V := fun x hx =>
    ((h.entry _ hi).orbit hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn f V :=
    (continuousOn_const (c := (i,(0:ℝ)))).prodMk (continuousOn_id.prodMk hz)
  have hr : MapsTo (foot n) (f '' V) R.U := by
    rintro _ ⟨x,hx,rfl⟩
    exact R.covers i hi x hx
  obtain ⟨F,hF⟩ := R.atlas (isCompact_Icc.image_of_continuousOn hc) hr
  exact ⟨F,F.follows h hi fun x hx => hF ⟨x,hx,rfl⟩⟩

theorem orbit_cont : ContinuousOn (fun z : Vec q × ℝ => (D z.1).z₀ z.2) (sites K D) := by
  intro z hz
  obtain ⟨F,hF⟩ := h.local_atlas hz.1
  let p := fun i => ((i,(0:ℝ)),(D i).a,(D i).w₀,(D i).v)
  have hp : ContinuousOn p K :=
    (continuousOn_id.prodMk continuousOn_const).prodMk
      (h.entry_cont.prodMk (h.w₀.prodMk h.v))
  have ha : ContinuousOn (fun z : Vec q × ℝ => F.path z.1 (D z.1).w₀ 0 z.2) (sites K D) := by
    have hi : MapsTo Prod.fst (sites K D) K := fun _ hx => hx.1
    apply F.flow.smooth.continuous.comp_continuousOn
      (f := fun z : Vec q × ℝ => ((z.1,(0:ℝ)),(D z.1).a,(D z.1).w₀,z.2))
    exact (continuousOn_fst.prodMk continuousOn_const).prodMk
      ((h.entry_cont.comp continuousOn_fst hi).prodMk
        ((h.w₀.comp continuousOn_fst hi).prodMk continuousOn_snd))
  refine (ha _ hz).congr_of_eventuallyEq ?_ (hF.match_axis (h.entry _ hz.1) hz.2)
  have hc := hp.comp (continuous_fst.continuousOn (s := sites K D)) (fun _ hy => hy.1)
  filter_upwards [self_mem_nhdsWithin,(hc _ hz).eventually
    (F.flow.valid_open.eventually_mem hF)] with y hy hh
  exact (show F.ready y.1 (D y.1).v (D y.1).w₀ 0 from hh).match_axis (h.entry _ hy.1) hy.2

theorem atlas : ∃ F : Atlas K D, ∀ i ∈ K, F.ready i (D i).v (D i).w₀ 0 := by
  obtain ⟨R⟩ := h.fields.region
  have ho : ContinuousOn (onAxis D) (sites K D) :=
    (continuousOn_fst.prodMk continuousOn_const).prodMk (continuousOn_snd.prodMk h.orbit_cont)
  have hr : MapsTo (foot n) (onAxis D '' sites K D) R.U := by
    rintro _ ⟨z,hz,rfl⟩
    exact R.covers _ hz.1 _ hz.2
  obtain ⟨F,hF⟩ := R.atlas (h.sites_compact.image_of_continuousOn ho) hr
  exact ⟨F,fun i hi => F.follows h hi fun x hx => hF ⟨(i,x),⟨hi,hx⟩,rfl⟩⟩

end Base

structure Package (K : Set (Vec q)) (D : Vec q → Passage n d m) (γ ρ : ℝ)
    extends Atlas K D where
  base : Base K D γ
  radius : 0 < ρ
  prepared : ∀ i ∈ K, ∀ w ∈ closedBall (D i).w₀ ρ, ∀ e ∈ Icc (-ρ) ρ,
    toAtlas.ready i (D i).v w e

theorem Base.package (h : Base K D γ) : ∃ ρ, Nonempty (Package K D γ ρ) := by
  obtain ⟨F,hF⟩ := h.atlas
  let p := fun z : Vec q × Vec d × ℝ =>
    ((z.1,z.2.2),(D z.1).a,(D z.1).w₀ + z.2.1,(D z.1).v)
  have hi : MapsTo Prod.fst (K ×ˢ (univ : Set (Vec d × ℝ))) K := fun _ hy => hy.1
  have hc : ContinuousOn p (K ×ˢ univ) :=
    (continuousOn_fst.prodMk continuousOn_snd.snd).prodMk
      ((h.entry_cont.comp continuousOn_fst hi).prodMk
        (((h.w₀.comp continuousOn_fst hi).add continuousOn_snd.fst).prodMk
          (h.v.comp continuousOn_fst hi)))
  let P := fun (i : Vec q) (z : Vec d × ℝ) =>
    F.ready i (D i).v ((D i).w₀ + z.1) z.2
  have hu : ∀ i ∈ K, ∀ᶠ z in 𝓝[K ×ˢ (univ : Set (Vec d × ℝ))] (i,0), P z.1 z.2 := by
    intro i hii
    have ha : F.ready i (D i).v ((D i).w₀+0) 0 := by rw [add_zero]; exact hF i hii
    exact (hc (i,0) ⟨hii,mem_univ _⟩).eventually (F.flow.valid_open.eventually_mem ha)
  obtain ⟨r,hr,hh⟩ := compact_radius h.compact hu
  refine ⟨r,⟨⟨F,h,hr,?_⟩⟩⟩
  intro i hii w hw e he
  have ha : ‖(w-(D i).w₀,e)‖ ≤ r := by
    rw [Prod.norm_def,Real.norm_eq_abs,← dist_eq_norm]
    exact max_le hw (abs_le.mpr he)
  have hb := hh _ hii _ ha
  change F.ready i (D i).v ((D i).w₀+(w-(D i).w₀)) e at hb
  rwa [add_sub_cancel] at hb

end Passage
end ReturnLaws
