module

public import Statement
public import Proofs.GraphCenter
public import Proofs.LineCompact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## First-order correction of an oriented line, including its dual -/

set_option synthInstance.maxHeartbeats 180000
namespace Feedback
open Perron
variable {s j p i k : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
    {V : Data → Vec s}

namespace Solve

variable {A H : Op s} {q l : Row s}

def normalize (v w y : Vec s) :=
  y - (⟪w+v,y⟫ / ⟪w+v,v⟫) • v

theorem normalized (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hn : ⟪w+v,v⟫ ≠ 0) (he : e • y = w - a • v) :
    e • normalize v w y = w - v := by
  have hd : ⟪w+v,w-v⟫ = 0 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm v w,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv,hw]
    ring
  have hh : e * ⟪w+v,y⟫ = (1-a) * ⟪w+v,v⟫ := by
    rw [← real_inner_smul_right,he,inner_sub_right,real_inner_smul_right]
    rw [inner_sub_right] at hd
    rw [sub_eq_zero.mp hd]
    ring
  rw [normalize,smul_sub,smul_smul,← mul_div_assoc,hh,mul_div_cancel_right₀ _ hn,he]
  module

theorem right (hl : Leader A x 0) (hv : UnitLine A x v l) (hw : ‖w‖ = 1)
    (hn : ⟪w+v,v⟫ ≠ 0)
    (he : e • y = (A+e • H) w - (x+e*d) • w) :
    e • normalize v w ((damp A x v l).inverse (y + d • w - H w)) = w - v := by
  have hi := (hl.damped hv.1).invertible
  apply normalized (a := l w) hv.2 hw hn
  rw [← map_smul,hi.inverse_apply_eq,smul_sub,smul_add,he]
  simp only [damp,add_apply,sub_apply,smul_apply,outer,
    ContinuousLinearMap.smulRight_apply,show (1:Op s) = ContinuousLinearMap.id ℝ (Vec s) by rfl,
    ContinuousLinearMap.id_apply,map_sub,map_smul,hv.1.1,hv.1.2.2]
  module

theorem left (hl : Leader A x 0) (hv : UnitLine A x v l) (hw : q w = 1)
    {q' : Row s} (he : e • q' = (x+e*d) • q - q.comp (A+e • H))
    (hy : e • y = w - v) :
    e • (d • q - q.comp H - q' + q y • l).comp (damp A x v l).inverse = q - l := by
  have hi := (hl.damped hv.1).invertible
  have hq : e * q y = 1 - q v := by
    rw [← smul_eq_mul,← map_smul,hy,map_sub,hw]
  ext z
  obtain ⟨z,rfl⟩ := hi.surjective z
  rw [smul_apply,ContinuousLinearMap.comp_apply,hi.inverse_apply_eq.mpr rfl]
  have ha := congrArg (fun u : Row s => u z) he
  have hb := congrArg (fun u : Row s => u z) hv.1.2.1
  simp only [smul_apply,sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,
    smul_eq_mul] at ha hb
  simp only [damp,add_apply,sub_apply,smul_apply,outer,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,show (1:Op s) = ContinuousLinearMap.id ℝ (Vec s) by rfl,
    ContinuousLinearMap.id_apply,map_sub,map_smul,hv.1.2.2,smul_eq_mul]
  linear_combination -ha + hb + (l z) * hq

end Solve


def resolvent (D : Feedback s) (x : ℝ) :=
  (damp (D.P.A 0 x) (D.P.lam x) (D.r₀ x) (D.l₀ x)).inverse

namespace Admissible

variable (h : D.Admissible fromU)
include h

theorem unitLine (hx : x ∈ Icc D.P.u D.P.v) :
    UnitLine (D.P.A 0 x) (D.P.lam x) (D.r₀ x) (D.l₀ x) := by
  obtain ⟨⟨hv,hl,hw⟩,hn⟩ := (h.regular.data hx).2.1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [r₀,map_smul,hv,smul_comm]
  · rw [l₀,ContinuousLinearMap.smul_comp,hl,smul_comm]
  · rw [l₀,r₀,smul_apply,map_smul,hw,smul_eq_mul,smul_eq_mul,mul_one,
      ← sq,← sq_abs,h.orient,one_pow]
  · rw [r₀,norm_smul,Real.norm_eq_abs,h.orient,hn,one_mul]

theorem lam_smooth : ContDiffAt ℝ ∞ D.P.lam D.P.b := by
  have hd := cd_deriv (h.regular.action.at_point h.regular.center) (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_mem_set.mpr (Icc_mem_nhds h.regular.span.1 h.regular.span.2)]
    with y hy
  exact (h.regular.data hy).2.2.deriv.symm

theorem column_smooth : ContDiffAt ℝ ∞ D.r₀ D.P.b :=
  (contDiffAt_const (c := D.σ)).smul (h.regular.vector.at_point h.regular.center)

theorem row_smooth : ContDiffAt ℝ ∞ D.l₀ D.P.b :=
  (contDiffAt_const (c := D.σ)).smul (h.regular.row.at_point h.regular.center)

theorem resolvent_smooth : ContDiffAt ℝ ∞ D.resolvent D.P.b := by
  have ha := (h.regular.matrix_at h.regular.center).comp D.P.b
    (f := fun x => ((0:ℝ),x)) (by fun_prop)
  have hi := ((h.regular.data h.regular.center).1.damped (h.unitLine h.regular.center).1).invertible
  exact (hi.contDiffAt_map_inverse (n := ∞)).comp D.P.b
    ((ha.sub (cd_outer h.row_smooth h.column_smooth)).sub
      (h.lam_smooth.smul contDiffAt_const))

theorem unit_close (j : ℕ) : JetClose j D.P.unit D.r₀ D.P.b := by
  refine ((h.regular.dir_close h.controlled h.regular.span j).map
    (H := fun v => D.σ • v) (by fun_prop)).congr ?_ .rfl
  filter_upwards [Eventually.prod_inl h.sign (𝓝 D.P.b),Eventually.prod_inl h.controlled.2.1
    (𝓝 D.P.b)] with z ha hb
  rw [D.P.unit_eq hb,ha]

theorem dual_close (j : ℕ) : JetClose j D.P.dual D.l₀ D.P.b := by
  refine ((h.regular.dual_close h.controlled h.regular.span j).map
    (H := fun v => D.σ • v) (by fun_prop)).congr ?_ .rfl
  filter_upwards [Eventually.prod_inl h.sign (𝓝 D.P.b),Eventually.prod_inl h.controlled.2.1
    (𝓝 D.P.b)] with z ha hb
  rw [D.P.dual_eq hb,ha]

theorem graph_data :
    ∀ᶠ z in tube D.P.b, z.2 ∈ Icc D.P.u D.P.v ∧ D.P.Line z.1 z.2 ∧
      D.P.linearRate z.1 z.2 = D.P.lam z.2 + z.1 * D.P.drift z.1 z.2 ∧
      D.P.A z.1 z.2 = D.P.A 0 z.2 + z.1 • D.P.frame.H z.1 z.2 := by
  filter_upwards [h.line,h.regular.rate_eq h.controlled h.regular.span,
    (quotient₀_near (h.regular.matrix_at h.regular.center)).filter_mono (tube_le _),
    (eventually_mem_set.mpr (Icc_mem_nhds h.regular.span.1 h.regular.span.2)).prod_inr
      (𝓝[>] (0:ℝ))] with z hl hr hq hz
  exact ⟨hz,hl,hr,by rw [Contact.frame]; dsimp only; rw [hq,add_sub_cancel]⟩

end Admissible
end Feedback
end ReturnLaws

