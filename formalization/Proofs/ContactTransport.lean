module

public import Statement
public import Proofs.ContactCoordinate
public import Proofs.MovingDual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport along a terminal simple eigenline -/

theorem primitive_near {g : ℝ → ℝ} {x v : ℝ}
    (h : ContDiffAt ℝ ∞ g x) (hi : IntervalIntegrable g volume v x) :
    ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => ∫ t in v..s, g t) (g y) y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((h.of_le (m := 0) (by simp)).eventually (by simp))
  rw [Real.ball_eq_Ioo] at hs
  have hc : ∀ t ∈ Ioo (x-r) (x+r), ContinuousAt g t := fun t ht =>
    (show ContDiffAt ℝ 0 g t from hs ht).continuousAt
  have hx : x ∈ Ioo (x-r) (x+r) := ⟨by linarith,by linarith⟩
  filter_upwards [eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hx)] with y hy
  have hg : ContinuousOn g (uIcc x y) :=
    fun _ ht => (hc _ (ordConnected_Ioo.uIcc_subset hx hy ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (hi.trans hg.intervalIntegrable)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc _ hy) (hc _ hy)

theorem primitive_smooth {g : ℝ → ℝ} {x v : ℝ}
    (h : ContDiffAt ℝ ∞ g x) (hi : IntervalIntegrable g volume v x) :
    ContDiffAt ℝ ∞ (fun s => ∫ t in v..s, g t) x := by
  apply contDiffAt_infty.mpr
  intro i
  exact (cd_from_deriv (j := i) (primitive_near h hi) (h.of_le (by simp))).of_le (by simp)

open Moving
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}

def lift (P : Contact d) (x : ℝ) := Real.exp (∫ t in P.v..x, P.transport t)

def frame (P : Contact d) : Moving.Frame d where
  V := fun x => P.lift x • P.r x
  L := fun x => (P.lift x)⁻¹ • P.l x
  B := fun x => damp (P.A 0 x) (deriv P.S x) (P.r x) (P.l x)
  H := quotient₀ P.A

theorem lift_pos (P : Contact d) (x : ℝ) : 0 < P.lift x := Real.exp_pos _
@[simp] theorem lift_end (P : Contact d) : P.lift P.v = 1 := by simp [lift]
@[simp] theorem frame_end (P : Contact d) : P.frame.L P.v = P.l P.v := by simp [frame]

namespace Regular
variable (h : P.Regular n)
include h

theorem matrix_at (hx : x ∈ Icc P.u P.v) :
    ContDiffAt ℝ ∞ (Function.uncurry P.A) (0,x) :=
  h.matrix.at_point ⟨rfl,hx⟩

theorem perturb (hx : x ∈ Icc P.u P.v) :
    ContDiffAt ℝ ∞ (Function.uncurry P.frame.H) (0,x) :=
  quotient₀_smooth (h.matrix_at hx)

theorem transport_cd (hx : x ∈ Icc P.u P.v) :
    ContDiffAt ℝ ∞ P.transport x := by
  have ha := (h.perturb hx).comp x (f := fun t => (0,t)) (by fun_prop)
  have hl := h.row.at_point hx
  have hr := h.vector.at_point hx
  have hd := hl.clm_apply (ha.clm_apply hr)
  have h' := hd.sub (hl.clm_apply (cd_deriv hr (by simp)))
  simpa only [Function.comp_def,Function.uncurry,frame,quotient₀_zero,transport] using! h'

theorem transport_integrable {y : ℝ} (hx : x ∈ Icc P.u P.v) (hy : y ∈ Icc P.u P.v) :
    IntervalIntegrable P.transport volume x y :=
  (show ContinuousOn P.transport (uIcc x y) from fun _ ht =>
    (h.transport_cd (uIcc_subset_Icc hx hy ht)).continuousAt.continuousWithinAt).intervalIntegrable

theorem lift_cd (hx : x ∈ Icc P.u P.v) : ContDiffAt ℝ ∞ P.lift x :=
  (primitive_smooth (h.transport_cd hx)
    (h.transport_integrable (right_mem_Icc.mpr h.uv.le) hx)).exp

theorem lift_deriv (hx : x ∈ Icc P.u P.v) :
    HasDerivAt P.lift (P.lift x * P.transport x) x :=
  (primitive_near (h.transport_cd hx)
    (h.transport_integrable (right_mem_Icc.mpr h.uv.le) hx)).self_of_nhds.exp


theorem V_cd (hx : x ∈ Icc P.u P.v) : ContDiffAt ℝ ∞ P.frame.V x :=
  (h.lift_cd hx).smul (h.vector.at_point hx)
theorem L_cd (hx : x ∈ Icc P.u P.v) : ContDiffAt ℝ ∞ P.frame.L x :=
  ((h.lift_cd hx).inv (P.lift_pos x).ne').smul (h.row.at_point hx)
theorem B_cd (hx : x ∈ Icc P.u P.v) : ContDiffAt ℝ ∞ P.frame.B x := by
  have ha := (h.matrix_at hx).comp x (f := fun y => ((0:ℝ),y)) (by fun_prop)
  have hv := cd_outer (h.row.at_point hx) (h.vector.at_point hx)
  exact (ha.sub hv).sub ((cd_deriv (h.action.at_point hx) (by simp)).smul contDiffAt_const)

theorem test (hx : x ∈ Icc P.u P.v) : P.frame.L x (P.frame.V x) = 1 := by
  simp [frame,(h.data hx).2.1.1.2.2,(P.lift_pos x).ne']

theorem right_balance (hx : x ∈ Icc P.u P.v) :
    P.frame.L x (deriv P.frame.V x) = P.frame.L x (P.frame.H 0 x (P.frame.V x)) := by
  have hd : deriv P.frame.V x =
      P.lift x • deriv P.r x + (P.lift x * P.transport x) • P.r x :=
    ((h.lift_deriv hx).fun_smul
      ((h.vector.at_point hx).differentiableAt (by simp)).hasDerivAt).deriv
  rw [hd]
  simp only [frame,quotient₀_zero,transport,smul_apply,map_add,map_smul,
    (h.data hx).2.1.1.2.2,smul_eq_mul]
  ring

theorem left_balance (hx : x ∈ Icc P.u P.v) :
    deriv P.frame.L x (P.frame.V x) + P.frame.L x (P.frame.H 0 x (P.frame.V x)) = 0 := by
  rw [← h.right_balance hx]
  have hd := (((h.L_cd hx).differentiableAt (by simp)).hasDerivAt.clm_apply
    ((h.V_cd hx).differentiableAt (by simp)).hasDerivAt).hasDerivWithinAt
    (s := Icc P.u P.v)
  have he := hd.congr (f₁ := fun _ => (1:ℝ)) (fun _ hy => (h.test hy).symm) (h.test hx).symm
  exact (he.derivWithin (uniqueDiffOn_Icc h.uv _ hx)).symm.trans
    ((hasDerivWithinAt_const x (Icc P.u P.v) (1:ℝ)).derivWithin (uniqueDiffOn_Icc h.uv _ hx))


theorem block_act (hx : x ∈ Icc P.u P.v) (z : Vec d) :
    P.frame.B x z + P.frame.L x z • P.frame.V x =
      P.A 0 x z - P.lam x • z := by
  have he : P.frame.L x z • P.frame.V x = P.l x z • P.r x := by
    change ((P.lift x)⁻¹ * P.l x z) • P.lift x • P.r x = _
    rw [smul_smul,mul_right_comm,inv_mul_cancel₀ (P.lift_pos x).ne',one_mul]
  rw [he]
  simp only [frame,damp,sub_apply,outer,ContinuousLinearMap.smulRight_apply,
    (h.data hx).2.2.deriv,smul_apply,one_apply_eq_self]
  abel

theorem right_block (hx : x ∈ Icc P.u P.v) :
    P.frame.B x (P.frame.V x) = -P.frame.V x := by
  have he := h.block_act hx (P.frame.V x)
  rw [h.test hx,one_smul] at he
  have h₁ : P.A 0 x (P.frame.V x) = P.lam x • P.frame.V x := by
    change P.A 0 x (P.lift x • P.r x) = P.lam x • P.lift x • P.r x
    rw [map_smul,(h.data hx).2.1.1.1,smul_comm]
  rw [h₁,sub_self] at he
  exact eq_neg_of_add_eq_zero_left he

theorem left_block (hx : x ∈ Icc P.u P.v) (z : Vec d) :
    P.frame.L x (P.frame.B x z) = -P.frame.L x z := by
  have he := congrArg (P.frame.L x) (h.block_act hx z)
  have h₁ : P.frame.L x (P.A 0 x z) = P.lam x * P.frame.L x z := by
    have hh := DFunLike.congr_fun (h.data hx).2.1.1.2.1 z
    change P.l x (P.A 0 x z) = P.lam x * P.l x z at hh
    simp only [frame,smul_apply,smul_eq_mul,hh]
    ring
  rw [map_add,map_smul,h.test hx,smul_eq_mul,mul_one,map_sub,h₁,map_smul,smul_eq_mul,
    sub_self] at he
  exact eq_neg_of_add_eq_zero_left he

theorem forward : P.frame.Regular P.u P.v 1 := by
  refine ⟨abs_one,h.uv,fun _ => h.V_cd,fun _ => h.L_cd,fun _ => h.B_cd,?_,
    fun _ => h.perturb,fun _ => h.test,fun _ => h.left_block,fun _ => h.left_balance⟩
  intro x hx
  change Below (damp _ (deriv P.S x) _ _) 0
  rw [(h.data hx).2.2.deriv]
  exact (h.data hx).1.damped (h.data hx).2.1.1

theorem reverse : P.frame.dual.Regular P.u P.v (-1) :=
  h.forward.dual (fun _ => h.right_block) (fun _ => h.right_balance)

end Regular
end Contact
end ReturnLaws
