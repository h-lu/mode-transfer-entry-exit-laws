module

public import Statement
public import Proofs.ShotRange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A common shooting interval and smooth extension for all allowed inputs -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

theorem Regular.smooth_matrix (h : P.Regular n) :
    Small fun e => SmoothNear (P.A e) (Icc P.u P.v) := by
  obtain ⟨U,hU,hi,hc⟩ := h.matrix
  have hm : Small fun e => ∀ y ∈ Icc P.u P.v, (e,y) ∈ U :=
    compact_tube isCompact_Icc fun y hy =>
      (eventually_mem_set.mpr (hU.mem_nhds (hi (show (0,y) ∈ {0} ×ˢ Icc P.u P.v from
        ⟨rfl,hy⟩)))).filter_mono (tube_le y)
  filter_upwards [hm] with e he
  refine ⟨(fun t => (e,t)) ⁻¹' U,hU.preimage (by fun_prop),fun _ hx => he _ hx,?_⟩
  exact hc.comp (g := Function.uncurry P.A)
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => hx)
end Contact

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

structure Route (S : Shot s) (R Q : ℝ) : Prop where
  stage : S.Stage
  ball : S.δ ≤ R
  bounds : S.D.Bounds 1 S.start S.right R Q

structure Journey (S : Shot s) (e R Q A : ℝ) : Prop where
  route : S.Route R Q
  eps : e ∈ Icc 0 R
  model : Nonempty (S.Model e)
  transfer : S.D.P.Transfer S.D.n e A
  line : S.D.P.Line e S.left
  dlin : 0 < S.dLin e

theorem routes (h : D.Admissible fromU) :
    Outer D fromU (fun S => ∃ R Q, S.Route R Q) := by
  obtain ⟨u,hu,hn⟩ := h.localN
  filter_upwards [ScaleLimit.pos,h.regular.coordinates,h.inside hu] with T hT hc ht
  refine ⟨hc,hn.mono (ht.trans Ioo_subset_Icc_self),?_⟩
  let S : Shot s := ⟨D,fromU,T,1⟩
  have hs : S.Stage := ⟨h,hT,hc,one_pos⟩
  have hv : D.Vanishes 1 S.start S.right := by
    by_cases hU : fromU = true
    · exact (h.fullN hU).mono hs.subset
    have hi : Icc S.start S.right ⊆ Icc (D.P.b-u) (D.P.b+u) := by
      have he : S.start = S.left := ite_eq_right hU
      rw [he]
      exact ht.trans Ioo_subset_Icc_self
    obtain ⟨h₀,r,hr,hj⟩ := hn.mono hi
    exact ⟨h₀,r,hr,fun _ hx _ he _ hj' => hj _ hx _ he _ (hj'.trans h.order)⟩
  obtain ⟨R,Q,hb⟩ := hv.bounds
  filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds hb.pos)]
    with δ hδ hd
  exact ⟨R,Q,⟨h,hT,hc,hδ⟩,hd.le,hb⟩


theorem Route.journeys (h : S.Route R Q) :
    ∃ A > 0, Small fun e => S.Journey e R Q A := by
  obtain ⟨A,hA,ht⟩ := h.stage.regular.transfer
  have hs : S.left ∈ Ioo S.D.P.u S.D.P.v :=
    ⟨h.stage.left_mem.1,h.stage.left_mem.2.trans h.stage.regular.span.2⟩
  have hl := tube_at (P := fun e x => S.D.P.Line e x)
    (h.stage.regular.line h.stage.admissible.controlled hs)
  refine ⟨A,hA,?_⟩
  filter_upwards [ht,h.stage.regular.smooth_matrix,hl,h.stage.dlin,
    ScaleLimit.id_zero.eventually (gt_mem_nhds h.bounds.pos)] with e he hm hb hd hr
  have he' : e ∈ Icc 0 R := ⟨he.pos.le,hr.le⟩
  refine ⟨h,he',model ?_,he,hb,hd⟩
  exact (h.bounds.field he' (hm.mono h.stage.subset)).mono fun _ hx =>
    ⟨hx.1,Metric.closedBall_subset_closedBall h.ball hx.2⟩

namespace Journey
variable (h : S.Journey e R Q A)
include h

theorem stage : S.Stage := h.route.stage
theorem pos : 0 < e := h.transfer.pos
theorem bound (hx : x ∈ Icc S.start S.right) :
    VectorTaylor.Data 2 (S.D.nonlin x e) R Q :=
  h.route.bounds.data _ hx _ h.eps

theorem safe {F : S.Model e} (hf : F.Safe d x) (hy : y ∈ Icc S.start x) :
    ‖S.y e d y‖ ≤ R := by
  rw [(hf.valid.mono (Icc_subset_uIcc hy)).eq]
  exact (hf.2 _ hy).trans h.route.ball

theorem initial {F : S.Model e} (hf : F.Valid d x) : S.error e d S.start = 0 := by
  obtain ⟨h₁,h₂⟩ := hf.error_zero h.transfer.lin h.line
  rw [error,h₁,h₂,norm_zero,add_zero,mul_zero]

end Journey
end Shot
end ReturnLaws
