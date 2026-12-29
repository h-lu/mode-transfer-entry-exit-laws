module

public import Statement
public import Proofs.LateSpectrum

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Local physical uniqueness by the complementary equations -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}

/-- Fix the scalar coordinate, and project the frozen equation along the graph tangent. -/
def transverse (G : Graph s) (S : Shot s) (z : Plane × Vec s) :=
  let x := z.1.1
  let m := z.1.2
  let y := z.2
  ice S.D x y - (S.D.l₀ x (ice S.D x y + y) - m) • G.tangentY 0 x m

namespace Germ
variable (h : G.Germ S)
include h

theorem transverse_smooth :
    ContDiffAt ℝ 1 (G.transverse S) ((S.D.P.b,0),0) := by
  let a := ((S.D.P.b,(0:ℝ)),(0:Vec s))
  have hf := ((ice_smooth h.admissible).of_le (m := 1) (by simp)).comp a
    (f := fun z : Plane × Vec s => (z.1.1,z.2)) (by fun_prop)
  have hl := (h.admissible.row_smooth.of_le (m := 1) (by simp)).comp a
    (f := fun z : Plane × Vec s => z.1.1) (by fun_prop)
  have ht := (tangent_smooth h).comp a (f := Prod.fst) contDiffAt_fst
  exact hf.sub (((hl.clm_apply (hf.add contDiffAt_snd)).sub contDiffAt_fst.snd).smul ht)

theorem transverse_zero : G.transverse S ((S.D.P.b,0),0) = 0 := by
  simp [transverse,(ice_at h.admissible).1]

theorem transverse_linear :
    HasFDerivAt (fun y => G.transverse S ((S.D.P.b,0),y))
      (S.D.P.A 0 S.D.P.b - outer (S.D.r₀ S.D.P.b) (S.D.l₀ S.D.P.b)) 0 := by
  have hf := (ice_at h.admissible).2
  have hl := (S.D.l₀ S.D.P.b).hasFDerivAt.comp (0:Vec s) (hf.add (hasFDerivAt_id _))
  have ht := hf.sub (hl.smul_const (S.D.r₀ S.D.P.b))
  simp only [transverse,h.tangent.self_of_nhds,sub_zero]
  have he : S.D.l₀ S.D.P.b ∘L (S.D.P.A 0 S.D.P.b + ContinuousLinearMap.id ℝ (Vec s)) =
      S.D.l₀ S.D.P.b := by
    rw [ContinuousLinearMap.comp_add,h.admissible.eigen.2.1,zero_smul,zero_add]
    rfl
  rw [he] at ht
  exact ht

theorem transverse_graph :
    ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), G.transverse S (z,G.Y 0 z.1 z.2) = 0 ∧
      S.D.l₀ z.1 (ice S.D z.1 (G.Y 0 z.1 z.2)) = G.f S 0 z.1 z.2 := by
  obtain ⟨_,_,_,_,hp⟩ := h.packet
  filter_upwards [slab_zero hp] with ⟨x,m⟩ hw
  obtain ⟨_,hy,hv⟩ := hw.site.invariant.self_of_nhds
  have ht := hw.site.frozen_pair
  change dual S 0 x (G.Y 0 x m) = m at hy
  rw [dual,ite_eq_left rfl] at hy
  rw [zero_smul,zero_add] at hv
  change G.f S 0 x m • G.tangentY 0 x m = ice S.D x (G.Y 0 x m) at hv
  have hh : S.D.l₀ x (ice S.D x (G.Y 0 x m)) = G.f S 0 x m := by
    rw [← hv,map_smul,ht,smul_eq_mul,mul_one]
  refine ⟨?_,hh⟩
  simp only [transverse,map_add,hh,hy,add_sub_cancel_right]
  exact sub_eq_zero.mpr hv.symm

theorem on_graph :
    ∀ᶠ z in 𝓝 (S.D.P.b,(0:Vec s)), ice S.D z.1 z.2 = 0 →
      z.2 = G.Y 0 z.1 (S.D.l₀ z.1 z.2) ∧ G.f S 0 z.1 (S.D.l₀ z.1 z.2) = 0 := by
  let a := (S.D.P.b,(0:ℝ))
  have hc := h.transverse_smooth
  have hi : (fderiv ℝ (G.transverse S) (a,0) ∘L
      ContinuousLinearMap.inr ℝ Plane (Vec s)).IsInvertible := by
    have hd : HasFDerivAt (fun y => G.transverse S (a,y))
        (fderiv ℝ (G.transverse S) (a,0) ∘L ContinuousLinearMap.inr ℝ Plane (Vec s)) 0 :=
      (hc.differentiableAt one_ne_zero).hasFDerivAt.comp 0 (f := fun y => (a,y))
        ((hasFDerivAt_const a 0).prodMk (hasFDerivAt_id _))
    rw [hd.unique h.transverse_linear]
    exact h.admissible.stable.invertible
  have hu := hc.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  let m := fun z : ℝ × Vec s => S.D.l₀ z.1 z.2
  have ht : Tendsto (fun z : ℝ × Vec s => (z.1,m z)) (𝓝 (S.D.P.b,0)) (𝓝 a) := by
    have hh := ((h.admissible.row_smooth.continuousAt.comp (x := (S.D.P.b,(0:Vec s)))
      (f := Prod.fst) continuousAt_fst).clm_apply continuousAt_snd)
    simpa only [a,map_zero] using! (continuousAt_fst.prodMk hh).tendsto
  have hv : Tendsto (fun p => (p,G.Y 0 p.1 p.2)) (𝓝 a) (𝓝 (a,0)) := by
    rw [← h.axis.self_of_nhds]
    exact continuousAt_id.prodMk h.graph.continuousAt
  filter_upwards [ht.eventually h.transverse_graph,
    (ht.prodMk_nhds continuousAt_snd.tendsto).eventually hu,(hv.comp ht).eventually hu]
    with ⟨x,y⟩ hG h₁ h₂ hy
  have h₀ : G.transverse S ((x,m (x,y)),y) = 0 := by
    change ice S.D x y = 0 at hy
    simp [transverse,m,hy]
  have he : y = G.Y 0 x (S.D.l₀ x y) :=
    (h₁.mp (h₀.trans h.transverse_zero.symm)).symm.trans
      (h₂.mp (hG.1.trans h.transverse_zero.symm))
  refine ⟨he,?_⟩
  change ice S.D x y = 0 at hy
  have hG₂ := hG.2
  change S.D.l₀ x (ice S.D x (G.Y 0 x (S.D.l₀ x y))) = G.f S 0 x (S.D.l₀ x y) at hG₂
  rw [← hG₂,← he,hy,map_zero]

theorem small_equilibria (hr : 0 < r) :
    ∃ ρ > 0, ∀ᶠ x in 𝓝 S.D.P.b, ∀ y : Vec s, ‖y‖ < ρ → S.D.field x y 0 = 0 →
      S.D.l₀ x y < r ∧ y = G.Y 0 x (S.D.l₀ x y) ∧ G.f S 0 x (S.D.l₀ x y) = 0 := by
  have hh := ((h.admissible.row_smooth.continuousAt.comp (x := (S.D.P.b,(0:Vec s)))
    (f := Prod.fst) continuousAt_fst).clm_apply continuousAt_snd)
  have hp := (hh.eventually (gt_mem_nhds (by simpa using hr :
    S.D.l₀ S.D.P.b (0:Vec s) < r))).and h.on_graph
  rw [nhds_prod_eq] at hp
  obtain ⟨u,hu,v,hv,he⟩ := mem_prod_iff.mp hp
  obtain ⟨ρ,hρ,hv'⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [eventually_mem_set.mpr hu] with x hx y hy hf
  have hm : (x,y) ∈ u ×ˢ v := ⟨hx,hv' (by simpa using hy)⟩
  exact ⟨(he hm).1,(he hm).2 hf⟩

end Germ

theorem Positive.physical_unique (h : G.Positive S r x)
    (hb : G.Root S x (G.branch S x)) (hm : G.branch S x ≤ r)
    (hy : S.D.l₀ x y < r ∧ y = G.Y 0 x (S.D.l₀ x y) ∧ G.f S 0 x (S.D.l₀ x y) = 0)
    (hp : 0 < S.D.l₀ x y) : y = G.equilibrium S x := by
  have he := h.unique ⟨hb.1,hm⟩ hb.2.1 ⟨hp,hy.1.le⟩ hy.2.2
  exact hy.2.1.trans (congrArg (G.Y 0 x) he)

end Graph
end ReturnLaws
