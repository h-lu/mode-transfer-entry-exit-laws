module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A compact parameter space for the witnessed turning points -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

/-- A potential with both witnessed zeros. We use only the functions on the
closed interval and its first three derivatives in the topology. -/
structure Member (a b : ℝ) (𝒦 : Set (ℝ → ℝ)) where
  Q : ℝ → ℝ
  mem : Q ∈ 𝒦
  smooth : ContDiffOn ℝ 6 Q (Icc a b)
  l : ℝ
  r : ℝ
  turns : Turns Q a l r b

namespace Member
variable (i : Member a b 𝒦)
theorem left : a < i.l := i.turns.1
theorem gap : i.l < i.r := i.turns.2.1
theorem right : i.r < b := i.turns.2.2.1
include i in
theorem span : a < b := i.left.trans (i.gap.trans i.right)
theorem zero_l : i.Q i.l = 0 := i.turns.2.2.2.1
theorem zero_r : i.Q i.r = 0 := i.turns.2.2.2.2.1
theorem simple_l : deriv i.Q i.l ≠ 0 := i.turns.2.2.2.2.2.1
theorem simple_r : deriv i.Q i.r ≠ 0 := i.turns.2.2.2.2.2.2.1
theorem negative {x : ℝ} (hx : x ∈ Ioo i.l i.r) : i.Q x < 0 :=
  i.turns.2.2.2.2.2.2.2.1 _ hx
theorem positive {x : ℝ} (hx : x ∈ Ico a i.l ∪ Ioc i.r b) : 0 < i.Q x :=
  i.turns.2.2.2.2.2.2.2.2 _ hx

def jetAt (n : ℕ) := iteratedDerivWithin n i.Q (Icc a b)
theorem zero_jet : i.jetAt 0 = i.Q := iteratedDerivWithin_zero
theorem jet_cont (hn : n ≤ 3) : ContinuousOn (i.jetAt n) (Icc a b) :=
  i.smooth.continuousOn_iteratedDerivWithin (by exact_mod_cast (show n ≤ 6 by omega))
    (uniqueDiffOn_Icc i.span)

theorem next (hn : n ≤ 2) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (i.jetAt n) (i.jetAt (n+1) x) (Icc a b) x := by
  unfold jetAt
  rw [iteratedDerivWithin_succ]
  exact (i.smooth.differentiableOn_iteratedDerivWithin
    (by exact_mod_cast (show n < 6 by omega)) (uniqueDiffOn_Icc i.span) _ hx).hasDerivWithinAt

def data (j : Fin 4) : C(Icc a b, ℝ) :=
  ⟨fun x => i.jetAt j x,(i.jet_cont (by omega : j.val ≤ 3)).domRestrict⟩

instance : PseudoMetricSpace (Member a b 𝒦) :=
  PseudoMetricSpace.induced data inferInstance

theorem induced : Topology.IsInducing (data (a := a) (b := b) (𝒦 := 𝒦)) :=
  Topology.IsInducing.induced _

theorem compact (hc : Compact a b 𝒦) : CompactSpace (Member a b 𝒦) := by
  constructor
  apply IsSeqCompact.isCompact
  intro f _
  obtain ⟨Q,hQ,φ,hφ,hf⟩ := hc.2 (fun n => (f n).Q) (fun n => (f n).mem)
  obtain ⟨hd,l,r,ht⟩ := hc.1 Q hQ
  let p : Member a b 𝒦 := ⟨Q,hQ,hd,l,r,ht⟩
  refine ⟨p,mem_univ _,φ,hφ,induced.tendsto_nhds_iff.mpr ?_⟩
  refine tendsto_pi_nhds.mpr fun j => ContinuousMap.tendsto_iff_tendstoUniformly.mpr ?_
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hf j (by omega) ε hε] with k hk y
  rw [dist_comm,Real.dist_eq]
  exact hk _ y.2

theorem evaluate {T : Type} [TopologicalSpace T] {S : Set T} {p : T → Member a b 𝒦}
    {g : T → ℝ} (hn : n ≤ 3) (hp : ContinuousOn p S) (hg : ContinuousOn g S)
    (hm : MapsTo g S (Icc a b)) : ContinuousOn (fun t => (p t).jetAt n (g t)) S := by
  let j : Fin 4 := ⟨n,by omega⟩
  have h₀ := ((continuous_apply j).comp induced.continuous).comp_continuousOn hp
  exact continuousOn_iff_continuous_domRestrict.mpr
    (h₀.domRestrict.eval (hg.domRestrict.subtype_mk (fun t => hm t.2)))

theorem point (hx : x ∈ Icc a b) : Continuous (fun i : Member a b 𝒦 => i.Q x) := by
  have hh := ((continuous_apply (0:Fin 4)).comp
    (induced (a := a) (b := b) (𝒦 := 𝒦)).continuous).eval (continuous_const (y := (⟨x,hx⟩ : Icc a b)))
  simpa only [Function.comp_def,data,ContinuousMap.coe_mk,Fin.val_zero,zero_jet] using hh

end Member

end Airy
end ReturnLaws
