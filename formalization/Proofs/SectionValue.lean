module

public import Statement
public import Proofs.SectionDecay
public import Proofs.EntrySeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform jets of the full incident scalar on the positive interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

open Layer
variable {f : Layer.Field (Vec q) ℝ}

def value (F : H.Walk (Stop.reflect X H.r)) (δ : ℝ) (k : ℕ)
    (f : Layer.Field (Vec q) ℝ) (i : Vec q) (e : ℝ) :=
  ValidIntegral.initial (D i) δ (F.expansion δ i) k e + suffix f i 0 e

theorem value_eq (hf : F.Represents δ k s f) (hi : i ∈ K) :
    EqOn (F.value δ k f i) ((D i).seriesValue X δ (F.expansion δ i) k) (Ioo 0 s) :=
  fun _ he => congrArg (ValidIntegral.initial (D i) δ (F.expansion δ i) k _ + ·)
    (setIntegral_congr_fun measurableSet_Ici (hf.2 i hi _ he))

theorem initial_jets (hδ : H.Tiny δ) (hx : Stop X H.r) (k : ℕ) :
    All K (fun _ => H.zone.params) (fun i => ValidIntegral.initial (D i) δ
      (F.expansion δ i) k) := by
  have hh := polynomial (p := fun i => (F.expansion δ i).row) (k := k)
    H.zone.opened.uniqueDiffOn (timeRect H) (fun j _ => (F.expansion_jets hδ hx j).1)
  have hw : All K (fun _ => H.zone.params) (fun i e =>
      poly (F.expansion δ i).row k (D i).a e) :=
    hh.pull (σ := id) (a := fun i e => ((D i).a,e))
      (fun _ _ => H.zone.opened.uniqueDiffOn) (mapsTo_id K)
      (fun _ _ _ _ => contDiffAt_const.prodMk contDiffAt_id)
      (fun i _ t _ => (hasFDerivAt_const (D i).a t).prodMk (hasFDerivAt_id t))
      (fun _ _ _ he => ⟨left_mem_Icc.mpr (le_add_of_nonneg_right H.radius.le),he⟩)
  have hv : All K (fun _ => H.zone.params) (fun i _ => (D i).θ) := by
    apply All.fixed hw.domain
    exact ⟨1,one_pos,fun i hi _ _ => (R.base.entry i hi).2.2.2.1.le⟩
  have ht : ContDiff ℝ ∞ (fun z : Row n × Vec n => z.1 (δ • z.2)) :=
    contDiff_fst.clm_apply ((contDiff_const (c := δ)).smul contDiff_snd)
  exact (hw.pair hv).map ht

theorem value_jets (hδ : H.Tiny δ) (hx : Stop X H.r) (hs : s ≤ H.r)
    (hf : F.Represents δ k s f) :
    All K (fun _ => Ioo 0 s) (F.value δ k f) := by
  have hu : ∀ _i ∈ K, UniqueDiffOn ℝ (Ioo (0:ℝ) s) := fun _ _ => isOpen_Ioo.uniqueDiffOn
  have hh := (F.initial_jets hδ hx k).restrict hu (fun _ _ => zone_in hs)
  have ht : All K (fun _ => Ioo 0 s) (fun i => suffix f i 0) := by
    refine All.of_derivatives hu (fun i hi e he =>
      (hf.1.suffix_cd hi le_rfl).contDiffAt (isOpen_Ioo.mem_nhds he)) ?_
    intro j
    obtain ⟨C,hC,hb⟩ := hf.1.suffix_bound j
    exact ⟨C,hC,fun _ hi _ he => hb _ hi 0 le_rfl _ he⟩
  exact (hh.pair ht).map (p := fun z : ℝ × ℝ => z.1+z.2) (contDiff_fst.add contDiff_snd)

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
