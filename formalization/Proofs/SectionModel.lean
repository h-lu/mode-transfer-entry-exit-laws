module

public import Statement
public import Proofs.SectionOrigin
public import Proofs.SectionSlices

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform mixed derivatives of the displaced linearization -/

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

/-- The stopped parameter occurs in the smooth physical matrix through
the terminal value. All its derivatives are already controlled by the layer. -/
theorem terminalJets (hδ : H.Tiny δ) (hx : Stop X H.r) :
    All K (fun _ => H.zone.params) (fun i => F.terminal i δ) := by
  have hb := Stop.reflect_jet H.radius hx
  exact All.of_derivatives (fun _ _ => H.zone.opened.uniqueDiffOn)
    (fun _ hi _ he => (F.terminal_cd hi hδ hb).contDiffAt (H.zone.opened.mem_nhds he))
    (fun j => F.terminal_bound hδ hb j)

theorem parameter (H : R.Gauge) :
    All K (fun _ => H.zone.params) (fun _ => id) :=
  All.affine (fun _ _ => H.zone.opened.uniqueDiffOn)
    (fun _ _ _ _ => contDiffAt_id)
    ⟨H.r,H.radius,fun _ _ e he => by simpa only [id_eq,Real.norm_eq_abs] using (param (H := H) he)⟩
    (fun _ _ _ _ => hasFDerivAt_id _)

theorem widen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec q → ℝ → E} (h : All K (fun _ => H.zone.params) g) :
    Rect H.strip H.zone.params (fun i _ => g i) K :=
  h.pull (σ := id) (a := fun _ => Prod.snd)
    (fun i _ => (H.unique i).prod H.zone.opened.uniqueDiffOn) (mapsTo_id K)
    (fun _ _ _ _ => contDiffAt_snd) (fun _ _ _ _ => hasFDerivAt_snd)
    (fun _ _ _ hx => hx.2)

theorem modelJets (hδ : H.Tiny δ) (hx : Stop X H.r) :
    Rect H.strip H.zone.params (fun i => F.model i δ) K := by
  have hh := (SectionJet.lift H.anchors H.zone.opened.uniqueDiffOn).pair
    (widen ((F.terminalJets hδ hx).pair (parameter H)))
  let g : Input q n d × Vec d × ℝ → Input q n d :=
    fun z => (z.1.1,z.1.2.1,z.2.1,0,z.2.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  exact hh.map (R.linear_cd.comp hg)

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
