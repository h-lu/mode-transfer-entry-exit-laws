module

public import Statement
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform local estimates including the zero parameter -/

namespace Surface

variable {X : Type} [TopologicalSpace X] {x : X} {b : ℝ}

/-- Allow ε to be zero while all spatial variables range over open neighborhoods. -/
def slab (x : X) := (𝓝[≥] (0:ℝ)) ×ˢ (𝓝 x)

theorem slab_le (x : X) : slab x ≤ 𝓝 (0,x) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono nhdsWithin_le_nhds le_rfl

theorem slab_pos (x : X) : ∀ᶠ z in slab x, 0 ≤ z.1 :=
  (show ∀ᶠ e in 𝓝[≥] (0:ℝ), 0 ≤ e from self_mem_nhdsWithin).prod_inl _

theorem slab_at {P : ℝ × X → Prop} (h : ∀ᶠ z in slab x, P z) : P (0,x) :=
  h.curry.self_of_nhdsWithin (by exact le_rfl : (0:ℝ) ∈ Ici (0:ℝ)) |>.self_of_nhds

theorem slab_iff {P : ℝ × X → Prop} :
    (∀ᶠ z in slab x, P z) ↔
      (∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ (𝓝 x), P z) ∧ ∀ᶠ y in 𝓝 x, P (0,y) := by
  rw [slab,← Ioi_union_left,nhdsWithin_union,nhdsWithin_singleton,sup_prod,pure_prod,
    eventually_sup,eventually_map]

theorem slab_tendsto {Y : Type} [TopologicalSpace Y] {y : Y} {f : ℝ × X → Y}
    (hp : Tendsto f ((𝓝[>] (0:ℝ)) ×ˢ (𝓝 x)) (𝓝 y))
    (hz : Tendsto (fun t => f (0,t)) (𝓝 x) (𝓝 y)) : Tendsto f (slab x) (𝓝 y) := by
  intro u hu
  exact slab_iff.mpr ⟨hp hu,hz hu⟩

theorem slab_zero {P : ℝ × X → Prop} (h : ∀ᶠ z in slab x, P z) :
    ∀ᶠ y in 𝓝 x, P (0,y) := (slab_iff.mp h).2

theorem slab_local {P : ℝ → X → Prop} (h : ∀ᶠ z in slab x, P z.1 z.2) :
    ∀ᶠ z in slab x, ∀ᶠ y in 𝓝 z.2, P z.1 y := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  filter_upwards [(show ∀ᶠ e in 𝓝[≥] (0:ℝ), e ∈ u from hu).prod_inl (𝓝 x),
    (eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ v from hv)).prod_inr (𝓝[≥] (0:ℝ))]
    with z hu' hv'
  exact hv'.mono fun y hy => h (a := (z.1,y)) ⟨hu',hy⟩

theorem slab_fst {Y : Type} [TopologicalSpace Y] (x : X) (y : Y) :
    Tendsto (fun z : ℝ × X × Y => (z.1,z.2.1)) (slab (x,y)) (slab x) :=
  tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)

theorem slab_snd (x : X) : Tendsto (@Prod.snd ℝ X) (slab x) (𝓝 x) := tendsto_snd

theorem slab_eps (x : X) : Tendsto (@Prod.fst ℝ X) (slab x) (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem slab_rectangle {P : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ z in slab (b,(0:ℝ)), P z) :
    ∃ d > 0, ∃ r > 0, ∃ ρ > 0, ∀ x ∈ Icc (b-d) (b+d), ∀ m ∈ Icc (-r) r,
      ∀ e ∈ Icc 0 ρ, P (e,x,m) := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  rw [nhds_prod_eq] at hv
  obtain ⟨s,hs,t,ht,hv⟩ := mem_prod_iff.mp hv
  obtain ⟨d,hd,hx⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨ρ,hρ,he⟩ := Metric.mem_nhdsWithin_iff.mp hu
  rw [Real.ball_eq_Ioo] at hx hm he
  refine ⟨d/2,half_pos hd,r/2,half_pos hr,ρ/2,half_pos hρ,?_⟩
  rintro x ⟨h₁,h₂⟩ m ⟨h₃,h₄⟩ e ⟨h₅,h₆⟩
  exact h ⟨he ⟨⟨by linarith,by linarith⟩,h₅⟩,hv ⟨hx ⟨by linarith,by linarith⟩,
    hm ⟨by linarith,by linarith⟩⟩⟩

end Surface
end ReturnLaws

