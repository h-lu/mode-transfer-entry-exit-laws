module

public import Statement
public import Proofs.EntryQuadratic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Physical agreement of the smooth, quadratically decaying remainder -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))


theorem physical_force (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Icc 0 H.r) (ht : 0 ≤ t) :
    (F.field δ i t e).2 = (D i).F ((D i).a + X (e*t)) (F.W i δ e t) (F.Y i δ e t) e :=
  (F.y_deriv i δ e t).unique
    ((F.physical hi hδ he (actual_stop hx he.1)).2.2 t ht).2

theorem correction_eq_remainder (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Icc 0 H.r) (ht : 0 ≤ t) :
    F.correction δ i t e = (D i).remainder X δ e t := by
  have hl := F.selected hi hδ he (actual_stop hx he.1)
  have hr : R.matrix (F.endpoint δ i t e) = F.model i δ (loc (Stop.reflect X H.r) (D i) e t) e :=
    rfl
  rw [correction,hr,F.physical_force hi hδ hx he ht,loc,Stop.pos_arg _ (mul_nonneg he.1 ht)]
  have hz := F.loc_actual hi (actual_stop hx he.1) ht
  unfold loc at hz
  simp only [F.model_eq hi hδ hx hz he,remainder,hl.2.1 ht,hl.2.2 ht,quick]

theorem endpoint_cd (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ H.zone.params) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (timed (F.endpoint δ) i)) (e,t) := by
  have hd := (F.terminal_cd hi hδ (Stop.reflect_jet H.radius hx)).contDiffAt
    (H.zone.opened.mem_nhds he)
  have h₁ := (F.args_cd i δ).contDiffAt (x := (e,t))
  exact ((h₁.fst.fst.prodMk (hd.comp (e,t) (f := Prod.fst) contDiffAt_fst)).prodMk contDiffAt_const)

theorem correction_cd (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ H.zone.params) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (timed (F.correction δ) i)) (e,t) := by
  have h₁ := (F.args_cd i δ).contDiffAt (x := (e,t))
  have h₂ := F.endpoint_cd hi hδ hx he t
  exact ((R.pulse_cd.contDiffAt.comp (e,t) h₁).snd).sub
    ((R.matrix_cd.contDiffAt.comp (e,t) h₂).clm_apply h₁.snd)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
