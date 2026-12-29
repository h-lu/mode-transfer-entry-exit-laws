module

public import Statement
public import Proofs.MixedSeed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Compactness and uniqueness for the entrance value of the nonlinear reference -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
  {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
  {X : ℝ → ℝ} {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge} {Z : R.Forward id}

theorem incoming_cont (hi : i ∈ K) (he : 0 < e)
    (hz : ∀ᶠ t in 𝓝 e, Gauge.Walk.Recognized Z i δ t) :
    ContinuousAt (fun t => ((D i).incoming δ t).w (D i).u) e ∧
    ContinuousAt (fun t => ((D i).incoming δ t).y (D i).u) e := by
  have hx := right_mem_Icc.mpr (R.base.entry i hi).au.le
  have hs := Z.line_param i δ he (D i).u
  exact ⟨hs.fst.congr (hz.mono fun _ h => (h.2.2.2.2.1 hx).symm),
    hs.snd.congr (hz.mono fun _ h => (h.2.2.2.2.2 hx).symm)⟩

namespace Shooting
variable {T : R.Shooting i}

theorem closed {F : Filter ℝ} [F.NeBot] {Y : ℝ → Vec n}
    (he : 0 < e) (hw : ContinuousAt (fun t => ((D i).incoming δ t).w (D i).u) e)
    (hf : ContinuousAt (fun t => ((D i).incoming δ t).y (D i).u) e)
    (h : F ≤ 𝓝 e) (hy : Tendsto Y F (𝓝 y))
    (ht : ∀ᶠ t in F, T.Fits δ t (slack ξ t) (Y t)) : T.Fits δ e (slack ξ e) y := by
  have hp : Continuous (D i).proj := by unfold proj; fun_prop
  have hr (x) : Tendsto (fun t => (T.run t (((D i).incoming δ t).w (D i).u) (Y t) x).2) F
      (𝓝 (T.run e (((D i).incoming δ e).w (D i).u) y x).2) := by
    have hs : Tendsto (fun t => (t,((D i).incoming δ t).w (D i).u,Y t)) F
        (𝓝 (e,((D i).incoming δ e).w (D i).u,y)) :=
      (tendsto_id.mono_left h).prodMk_nhds ((hw.tendsto.mono_left h).prodMk_nhds hy)
    exact (T.cont e he _ _ x).snd.tendsto.comp hs
  have hc : ContinuousAt (slack ξ) e := by unfold slack; fun_prop (disch := exact he.ne')
  exact ⟨tendsto_nhds_unique_of_eventuallyEq ((hp.tendsto _).comp hy)
      ((hp.tendsto _).comp (hf.tendsto.mono_left h)) (ht.mono fun _ hu => hu.1),
    tendsto_nhds_unique_of_eventuallyEq ((((D i).l (D i).v).continuous.tendsto _).comp
      (hr (D i).v)) tendsto_const_nhds (ht.mono fun _ hu => hu.2.1),
    fun x hx => le_of_tendsto_of_tendsto (hr x).norm (hc.tendsto.mono_left h)
      (ht.mono fun _ hu => hu.2.2 x hx)⟩

theorem reference_cont (T : R.Shooting i)
    (hb : ∀ᶠ t in 𝓝 e, R.EndBox i δ t χ (slack ξ t) M)
    (hz : ∀ᶠ t in 𝓝 e, Gauge.Walk.Recognized Z i δ t) :
    ContinuousAt (fun t => ((D i).reference δ t χ).2 (D i).u) e := by
  let Y := fun t => ((D i).reference δ t χ).2 (D i).u
  have h₀ := hb.self_of_nhds
  have hi := h₀.side.u_mem
  have hc := incoming_cont h₀.mem h₀.step hz
  apply (isCompact_closedBall (0:Vec n) 1).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hb] with t h
    rw [mem_closedBall,dist_zero_right]
    exact ((h.chosen.2.2.2.2 _ hi).trans (h.weight _ hi)).trans
      (by linarith only [h.twice,h.tiny,h.tag])
  intro y _ hy
  let F := comap Y (𝓝 y) ⊓ 𝓝 e
  have hn : F.NeBot := by
    simpa only [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] using hy
  have ht : Tendsto Y F (𝓝 y) := tendsto_comap.mono_left inf_le_left
  exact T.determined h₀ (closed h₀.step hc.1 hc.2 inf_le_right ht
    ((hb.filter_mono inf_le_right).mono fun _ h => T.fits h))

end Shooting

end Plant
end Passage
end ReturnLaws
