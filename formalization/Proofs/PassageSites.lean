module

public import Statement
public import Proofs.FlowChart
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Compact parameter families with variable entry and observation sections -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

def strip (K : Set (Vec q)) (a b : Vec q → ℝ) :=
  {z : Vec q × ℝ | z.1 ∈ K ∧ z.2 ∈ Icc (a z.1) (b z.1)}

theorem strip_compact {u v : Vec q → ℝ} (hk : IsCompact K)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) (he : ∀ i ∈ K, u i ≤ v i) :
    IsCompact (strip K u v) := by
  let F := fun z : Vec q × ℝ => (z.1,AffineMap.lineMap (u z.1) (v z.1) z.2)
  have hi : strip K u v = F '' (K ×ˢ Icc 0 1) := by
    ext ⟨i,x⟩
    constructor
    · rintro ⟨hi,hx⟩
      change x ∈ Icc (u i) (v i) at hx
      rw [← uIcc_of_le (he i hi),← segment_eq_uIcc,segment_eq_image_lineMap] at hx
      obtain ⟨t,ht,rfl⟩ := hx
      exact ⟨(i,t),⟨hi,ht⟩,rfl⟩
    rintro ⟨⟨i,t⟩,⟨hi,ht⟩,hF⟩
    rw [← hF]
    refine ⟨hi,?_⟩
    change AffineMap.lineMap (u i) (v i) t ∈ Icc (u i) (v i)
    rw [← uIcc_of_le (he _ hi),← segment_eq_uIcc,segment_eq_image_lineMap]
    exact ⟨t,ht,rfl⟩
  rw [hi]
  apply (hk.prod isCompact_Icc).image_of_continuousOn
  have h₁ := hu.comp (continuous_fst.continuousOn (s := K ×ˢ Icc (0:ℝ) 1)) (fun _ hx => hx.1)
  have h₂ := hv.comp (continuous_fst.continuousOn (s := K ×ˢ Icc (0:ℝ) 1)) (fun _ hx => hx.1)
  simp only [F,AffineMap.lineMap_apply_module']
  exact continuousOn_fst.prodMk ((continuousOn_snd.smul (h₂.sub h₁)).add h₁)

structure Base (K : Set (Vec q)) (D : Vec q → Passage n d m) (γ : ℝ) : Prop where
  compact : IsCompact K
  fields : Fields K D
  rates : Rates K D
  initial : ContinuousOn (fun i => ((D i).a,(D i).w₀,(D i).θ,(D i).u,(D i).v)) K
  fixed : ∀ i ∈ K, ∀ j ∈ K, (D i).left = (D j).left ∧ (D i).right = (D j).right
  pos : 0 < γ
  entry : ∀ i ∈ K, (D i).EntrySide γ

theorem Family.base (h : Family K D) : ∃ γ, Base K D γ ∧ ∀ i ∈ K, (D i).Admissible γ := by
  obtain ⟨hk,hf,hr,hc,hx,γ,hγ,ha⟩ := h
  refine ⟨γ,⟨hk,hf,hr,?_,hx,hγ,fun i hi => (ha i hi).1⟩,ha⟩
  exact hc.fst.prodMk (hc.snd.fst.prodMk (hc.snd.snd.fst.prodMk
    (hc.snd.snd.snd.fst.prodMk hc.snd.snd.snd.snd.snd)))

theorem Upstream.base (h : P.Upstream) :
    ∃ γ, Base ({0} : Set (Vec 0)) (fun _ => P) γ := by
  obtain ⟨_,hf,hr,γ,hγ,ha⟩ := h
  exact ⟨γ,isCompact_singleton,hf,hr,continuousOn_const,
    fun _ _ _ _ => ⟨rfl,rfl⟩,hγ,fun _ _ => ha⟩

def sites (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  strip K (fun i => (D i).a) (fun i => (D i).v)

theorem EntrySide.order (h : P.EntrySide γ) : P.a < P.v := h.2.1.trans_le h.2.2.1

theorem EntrySide.orbit (h : P.EntrySide γ) (hx : x ∈ Icc P.a P.v) :
    HasDerivAt P.z₀ (P.reduced x (P.z₀ x) 0) x := h.2.2.2.2.2.1 x hx

theorem EntrySide.init (h : P.EntrySide γ) : P.z₀ P.a = P.w₀ := h.2.2.2.2.1

namespace Base
variable (h : Base K D γ)
include h

theorem entry_cont : ContinuousOn (fun i => (D i).a) K := h.initial.fst
theorem w₀ : ContinuousOn (fun i => (D i).w₀) K := h.initial.snd.fst
theorem angle : ContinuousOn (fun i => (D i).θ) K := h.initial.snd.snd.fst
theorem u : ContinuousOn (fun i => (D i).u) K := h.initial.snd.snd.snd.fst
theorem v : ContinuousOn (fun i => (D i).v) K := h.initial.snd.snd.snd.snd

theorem sites_compact : IsCompact (sites K D) :=
  strip_compact h.compact h.entry_cont h.v (fun _ hi => (h.entry _ hi).order.le)

end Base
end Passage
end ReturnLaws
