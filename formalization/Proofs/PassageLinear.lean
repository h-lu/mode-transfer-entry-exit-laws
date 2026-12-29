module

public import Statement
public import Proofs.PassageMotion
public import Proofs.AbscissaBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The linear field at the actual slow coordinate and continuity through crossings -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Metric

theorem Base.plant (h : Base K D γ) : ∃ ρ, Nonempty (Plant K D γ ρ) := by
  obtain ⟨_,⟨R⟩⟩ := h.package
  exact R.plant

theorem Chart.linear_zero (h : P.Chart ρ) (hρ : 0 ≤ ρ) (hx : x ∈ Icc P.a P.v) :
    P.lin x P.w₀ 0 = P.A₀ x := by
  unfold lin A₀ F k
  rw [(h.2 _ (mem_closedBall_self hρ) _ (left_mem_Icc.mpr hρ)).2 _ hx |>.2.1 rfl rfl]

namespace Plant
variable (R : Plant K D γ ρ)

def component (z : Input q n d) (y : Vec n) :=
  (R.φ (z.1,z.2.1,z.2.2.1,y,z.2.2.2.2)).2.2

def linear (z : Input q n d) := fderiv ℝ (R.component z) 0

theorem component_cd : ContDiff ℝ ∞ (Function.uncurry R.component) :=
  R.smooth.snd.snd.comp (f := fun z : Input q n d × Vec n =>
    (z.1.1,z.1.2.1,z.1.2.2.1,z.2,z.1.2.2.2.2)) (by fun_prop)

theorem linear_cd : ContDiff ℝ ∞ R.linear :=
  R.component_cd.fderiv contDiff_const (by simp)

theorem linear_eq (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v)
    (hw : w ∈ closedBall (D i).w₀ ρ) (he : e ∈ Icc (-ρ) ρ) :
    (D i).lin x w e = R.linear (address D i x w 0 e) := by
  apply EventuallyEq.fderiv_eq
  filter_upwards [closedBall_mem_nhds (x := (0:Vec n)) R.radius] with y hy
  exact (congrArg (fun z : Output n d => z.2.2) (R.agrees _ hi _ hx _ hw _ hy _ he)).symm

theorem base_eq (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v) :
    (D i).A₀ x = R.linear (anchor D (i,x)) :=
  ((R.chart _ hi).linear_zero R.radius.le hx).symm.trans (R.linear_eq hi hx
    (mem_closedBall_self R.radius.le) ⟨neg_nonpos.mpr R.radius.le,R.radius.le⟩)

include R in
theorem lin_cont (hi : i ∈ K) (hw : w ∈ closedBall (D i).w₀ ρ) (he : e ∈ Icc (-ρ) ρ) :
    ContinuousOn (fun x => (D i).lin x w e) (Icc (D i).a (D i).v) :=
  (R.linear_cd.continuous.comp
    (f := fun x => address D i x w 0 e) (by unfold address; fun_prop)).continuousOn.congr
      (fun _ hx => R.linear_eq hi hx hw he)

end Plant

namespace Base
variable (h : Base K D γ)
include h

theorem linear_cont : ContinuousOn (fun z : Vec q × ℝ => (D z.1).A₀ z.2) (sites K D) := by
  obtain ⟨_,⟨R⟩⟩ := h.plant
  exact (R.linear_cd.continuous.comp_continuousOn h.anchor_cont).congr
    (fun _ hz => R.base_eq hz.1 hz.2)

theorem lam_cont : ContinuousOn (fun z : Vec q × ℝ => (D z.1).lam z.2) (sites K D) := by
  intro z hz
  exact (absc_continuous (h.entry _ hz.1).1).continuousAt.comp_continuousWithinAt
    (h.linear_cont z hz)

theorem cont_A (hi : i ∈ K) : ContinuousOn (D i).A₀ (Icc (D i).a (D i).v) :=
  h.linear_cont.comp (f := fun t => (i,t)) (by fun_prop) (fun _ ht => ⟨hi,ht⟩)

theorem cont_lam (hi : i ∈ K) : ContinuousOn (D i).lam (Icc (D i).a (D i).v) :=
  h.lam_cont.comp (f := fun t => (i,t)) (by fun_prop) (fun _ ht => ⟨hi,ht⟩)

theorem width : ∃ L > 0, ∀ i ∈ K, (D i).v - (D i).a ≤ L := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn (h.v.sub h.entry_cont)
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro i hi
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((hC _ hi).trans (le_max_right _ _)))

end Base
end Passage
end ReturnLaws
