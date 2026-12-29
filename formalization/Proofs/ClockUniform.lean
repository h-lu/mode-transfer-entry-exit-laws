module

public import Statement
public import Proofs.ClockActual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Simultaneous comparisons for the clock, with the enlarged allowance -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem Stage.modulation (h : S.Stage) :
    ∃ A > 0, Small fun e => ∀ t ∈ Icc (-S.T₁) S.T₁,
      0 < S.D.P.R S.D.n e t ∧ S.D.P.R S.D.n e t ≤ A ∧ |Real.log (S.D.P.R S.D.n e t)| ≤ A := by
  apply compact_bound (P := fun A e t =>
    0 < S.D.P.R S.D.n e t ∧ S.D.P.R S.D.n e t ≤ A ∧ |Real.log (S.D.P.R S.D.n e t)| ≤ A)
    isCompact_Icc (fun _ _ _ _ hle _ hi => ⟨hi.1,hi.2.1.trans hle,hi.2.2.trans hle⟩)
  intro t ht
  have hh := (h.regular.R_close h.admissible.controlled h.coord ht 0).limit
  have hp : 0 < S.D.P.reference (S.D.X t) := Real.exp_pos _
  let A := S.D.P.reference (S.D.X t) + 1 + |Real.log (S.D.P.reference (S.D.X t))|
  have h₁ : S.D.P.reference (S.D.X t) < A :=
    (lt_add_one _).trans_le (le_add_of_nonneg_right (abs_nonneg _))
  have h₂ : |Real.log (S.D.P.reference (S.D.X t))| < A :=
    lt_add_of_pos_left _ (by positivity)
  refine ⟨A,?_⟩
  filter_upwards [hh.eventually (lt_mem_nhds hp),hh.eventually (gt_mem_nhds h₁),
    (hh.log hp.ne').abs.eventually (gt_mem_nhds h₂)] with z ha hb hc
  exact ⟨ha,hb.le,hc.le⟩

theorem Route.incoming (h : S.Route R Q) (hω : Allowance ω₀) :
    Small fun e => ∀ d, Wide ω₀ e d → ∀ x ∈ Icc S.start S.left, ‖S.y e d x‖ ≤ e^2 := by
  obtain ⟨A,_,ξ,hξ,ha⟩ := h.approach (b := S.left) ⟨h.stage.ordered,h.stage.left_le⟩
    h.stage.left_mem.2 hω
  filter_upwards [ha,Graph.square_decay (show 0 < 3*ξ by positivity) 2] with e he hh
  intro d hd x hx
  have hg := he d hd
  have hj := hg.journey
  have hv := (hg.early _ hx).controls hj.dlin hd.1 (hg.error_bound hx).le
  exact hv.1.trans ((mul_le_mul_of_nonneg_left ((hg.early _ hx).small hj.pos) two_pos.le).trans hh)

structure Timing (S : Shot s) (T e d C ξ K L B A : ℝ) : Prop extends S.Prepared T e d C ξ K L B where
  pos : 0 < A
  modulation : ∀ t ∈ Icc (-S.T₁) S.T₁, 0 < S.D.P.R S.D.n e t ∧
    S.D.P.R S.D.n e t ≤ A ∧ |Real.log (S.D.P.R S.D.n e t)| ≤ A
  incoming : ∀ x ∈ Icc S.start S.left, ‖S.y e d x‖ ≤ e^2
  close : (S.edge+S.front C K)*e ≤ 1/2

def Timed (S : Shot s) (T : ℝ) :=
  ∀ ω₀, Allowance ω₀ → ∃ C ξ K L B A, Small fun e => ∀ d, Wide ω₀ e d →
    S.Timing T e d C ξ K L B A

theorem MassSetup.timed (h : S.MassSetup r K L H B) (hr : S.Route R Q) :
    S.Inner fun T => S.Timed T := by
  obtain ⟨A,hA,hm⟩ := h.stage.modulation
  filter_upwards [h.samples,ScaleLimit.pos] with T ht hT
  refine ⟨ht.1,?_⟩
  intro ω₀ hω
  obtain ⟨C,_,ξ,hξ,hh⟩ := ht.2 (enlarged ω₀) hω.enlarge
  obtain ⟨U,V,hb⟩ := h.stage.uniform h.positive hT hω.enlarge hξ hh
  obtain ⟨W,hw⟩ := hb.exists
  refine ⟨C,ξ,U,V,W,A,?_⟩
  filter_upwards [(heights_iff (P := fun e d => S.Prepared T e d C ξ U V W)).mp hw.uniform,
    hm,hr.incoming hω,ScaleLimit.mul_small (S.edge+S.front C U)
      (show (0:ℝ) < 1/2 by norm_num)] with e he he' hi hl d hd
  exact ⟨he d hd,hA,he',hi d hd,hl.le⟩

end Shot
end ReturnLaws
