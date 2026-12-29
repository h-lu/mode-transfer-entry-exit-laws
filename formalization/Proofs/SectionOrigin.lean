module

public import Statement
public import Proofs.SectionAxes
public import Proofs.AdjointPhysical

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds for the signed frame and the original matrix along the entrance -/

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

abbrev strip (H : R.Gauge) (i : Vec q) := (D i).early H.r

theorem unique (H : R.Gauge) (i : Vec q) : UniqueDiffOn ℝ (H.strip i) :=
  uniqueDiffOn_Icc (lt_add_of_pos_right _ H.radius)

theorem anchors (H : R.Gauge) :
    All K H.strip (fun i x => anchor D (i,x)) := by
  obtain ⟨C,hb⟩ := R.base.sites_compact.exists_bound_of_continuousOn R.base.anchor_cont
  apply All.affine (A := ((0:ℝ →L[ℝ] Vec q × ℝ).prod
    ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ →L[ℝ] Vec d × Vec n × ℝ))))
    (fun i _ => H.unique i)
  · intro i _ x _
    simp only [anchor,address]
    fun_prop
  · exact ⟨max 1 C,lt_max_of_lt_left one_pos,fun i hi x hx =>
      (hb (i,x) ⟨hi,(H.early_regular hi hx).1⟩).trans (le_max_right ..)⟩
  exact fun i _ x _ => (hasFDerivAt_const (i,(D i).a) x).prodMk ((hasFDerivAt_id x).prodMk
    (hasFDerivAt_const ((D i).w₀,(0:Vec n),(0:ℝ)) x))

theorem frame (H : R.Gauge) :
    All K H.strip (fun i x => ((D i).r x,(D i).l x)) := by
  have hb : All K H.strip (fun i x => R.origin i x) := H.anchors.map R.linear_cd
  have hd : All K H.strip (fun i x => R.tangent (i,x)) :=
    H.anchors.map ((R.linear_cd.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := (0,1,0,0,0))))
  obtain ⟨J,hJ,he⟩ := resolvent R.base
  apply (hb.pair hd).ode _ _ (axesField_cd hJ)
  · exact fun _ hi _ hx => R.axesField_eq he hi (H.early_regular hi hx)
  · intro i hi x hx
    exact ((R.base.entry i hi).vec.at_point (H.early_regular hi hx)).prodMk
      ((R.base.entry i hi).row.at_point (H.early_regular hi hx))
  obtain ⟨L,hL,hl⟩ := R.trace_bound
  exact ⟨L,zero_lt_one.trans_le hL,fun _ hi _ hx =>
    (norm_snd_le _).trans (hl _ hi _ (H.early_regular hi hx)).1⟩

theorem signedTrace (H : R.Gauge) : All K H.strip R.trace :=
  (H.anchors.map R.linear_cd).pair H.frame

theorem inverseJet (H : R.Gauge) :
    All K H.strip (fun i x => (clear (R.trace i x)).inverse) := by
  obtain ⟨J,hJ,he⟩ := resolvent R.base
  refine (H.signedTrace.map hJ).congr ?_ H.signedTrace.domain
    (fun _ hi _ hx => he _ (R.trace_mem hi (H.early_regular hi hx)))
  intro i hi x hx
  exact (simple R.base _ (R.trace_mem hi (H.early_regular hi hx))).stable.invertible.contDiffAt_map_inverse.comp
    x (clear_cd.contDiffAt.comp x (H.signedTrace.smooth _ hi _ hx))

end Gauge

end Plant

end Passage
end ReturnLaws
