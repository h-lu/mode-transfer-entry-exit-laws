module

public import Statement
public import Proofs.EntranceTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact equation for the corrected fast vector up to a short section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

theorem layer_deriv (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r) (ht : x ∈ (D i).early l) :
    let s := (x-(D i).a)/e
    HasDerivAt (F.Y i δ e) ((D i).A X δ e x (F.Y i δ e s) + F.correction δ i s e) s := by
  intro s
  have hw := Short.invert he.1 ht
  have hz : R.matrix (F.endpoint δ i s e) = (D i).A X δ e x := by
    change F.model i δ (loc (Stop.reflect X H.r) (D i) e s) e = _
    rw [loc,Stop.pos_arg _ (mul_nonneg he.1.le hw.1),hl.at_time he.1 hw]
    rw [mul_div_cancel₀ _ he.1.ne',add_sub_cancel]
    exact F.model_eq hi hδ hx (hl.regular (R.base.entry _ hi) ht).1 (Ioc_subset_Icc_self he)
  rw [correction,hz,quick,add_sub_cancel]
  exact F.y_deriv i δ e s

theorem adjusted_deriv (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r) (ht : x ∈ (D i).early l) :
    HasDerivAt (F.adjusted i δ e)
      ((1/e) • ((D i).A X δ e x (F.adjusted i δ e x) + F.sourceTail i δ e x)) x := by
  have hd := (F.layer_deriv hi hδ hx hl he ht).fun_sub (F.tail_deriv hi hδ hx _)
  apply (hd.scomp x (((hasDerivAt_id' x).sub_const (D i).a).div_const e)).congr_deriv
  simp only [adjusted,sourceTail,map_sub,sub_apply]
  congr 1
  abel

theorem adjusted_driven (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hl : (D i).Short X l) (he : e ∈ Ioc 0 (H.r/2)) :
    Driven ((D i).A X δ e) e (D i).a ((D i).a+l)
      (F.adjusted i δ e) (F.sourceTail i δ e) := by
  let P := D i
  have he' := H.in_right (Ioc_subset_Icc_self he)
  have ha : ContinuousOn (P.A X δ e) (P.early l) := by
    have hv := abs_le.mpr (show e ∈ Icc (-H.r) H.r from
      ⟨(neg_nonpos.mpr H.radius.le).trans he.1.le,he'.2⟩)
    have hc := R.lin_cont hi (F.terminal_near hi hδ hv) (abs_le.mp (hv.trans H.sub))
    unfold A P
    rw [F.selected_star hi hδ hx he']
    exact hc.mono (fun _ ht => (hl.regular (R.base.entry _ hi) ht).1)
  refine ⟨ha,?_,fun _ ht => F.adjusted_deriv hi hδ hx hl ⟨he.1,he'.2⟩ ht⟩
  let t := fun x => (x-P.a)/e
  have ht : Continuous t := by unfold t; fun_prop
  have hs (u) (hu : u ∈ H.zone.params) :
      Continuous (fun x => F.correction δ i (t x) u) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (F.correction_cd hi hδ hx hu (t x)).continuousAt.comp
        (f := fun x => (u,t x)) (continuous_const.prodMk ht).continuousAt)
  have hy : Continuous (F.initialTail i δ) :=
    continuous_iff_continuousAt.mpr (fun x => (F.tail_deriv hi hδ hx x).continuousAt)
  have hw := (hs e (H.right_zone (Ioc_subset_Icc_self he))).sub
    (hs 0 ⟨neg_lt_zero.mpr H.radius,H.radius⟩)
  exact hw.continuousOn.add ((ha.sub continuousOn_const).clm_apply (hy.comp ht).continuousOn)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
