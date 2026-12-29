module

public import Statement
public import Proofs.GapOutput

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform estimates in the balanced coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Arc
variable {J : P.Arc a b} {N : ℝ} {v : Vec n} {f : ℝ → Vec n}
open Channel

def factor (M : ℝ) := M + scale M

theorem factor_pos (h : 0 < M) : 0 < factor M := add_pos h (scale_pos h)

def budget (M : ℝ) := Lyapunov.cost 0 M (factor M)

theorem budget_pos (h : 0 < M) : 0 < budget M := cost_pos h.le (factor_pos h)

def Threshold (M e : ℝ) :=
  e*(factor M+2*factor M*factor M) ≤ 1/4 ∧ budget M*e ≤ 1/8

theorem threshold (M : ℝ) : Small (Threshold M) := by
  filter_upwards [ScaleLimit.mul_small (factor M+2*factor M*factor M)
    (show (0:ℝ) < 1/4 by norm_num),ScaleLimit.mul_small (budget M)
    (show (0:ℝ) < 1/8 by norm_num)] with e he h
  exact ⟨by rw [mul_comm]; exact he.le,h.le⟩

structure Estimate (J : P.Arc a b) (X : ℝ → ℝ) (δ e M : ℝ) : Prop where
  bounds : J.Bounds M
  field : P.Expansion X δ e M
  steps : Threshold M e

namespace Estimate
variable (h : J.Estimate X δ e M)
include h

theorem width : b-a ≤ M := by
  have hl := J.domain (left_mem_Icc.mpr J.span.le)
  have hr := J.domain (right_mem_Icc.mpr J.span.le)
  exact (sub_le_sub hr.2 hl.1).trans h.field.size

theorem cost_le : Lyapunov.cost a b (factor M) ≤ budget M := by
  unfold budget Lyapunov.cost
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (add_le_add_left h.width _) (slope_pos (factor_pos h.field.pos)).le

theorem step : Lyapunov.cost a b (factor M)*e ≤ 1/8 :=
  (mul_le_mul_of_nonneg_right h.cost_le h.field.small.1.le).trans h.steps.2

theorem channel (v : Vec n) :
    let f := J.column X δ e v
    Channel J.B (fun t => J.L t (f t)) (fun t => J.Q t (f t)) a b e (factor M) 1 :=
  h.bounds.channel h.field (le_add_of_nonneg_right (scale_pos h.field.pos).le)
    (le_add_of_nonneg_left h.field.pos.le) h.steps.1 (J.runs h.field v)

theorem input (v : Vec n) : |J.L a v| + ‖J.Q a v‖ ≤ (1+2*M)*‖v‖ := by
  have ht := left_mem_Icc.mpr J.span.le
  have hl := (J.L a).le_of_opNorm_le (h.bounds.data ht).1 v
  rw [← Real.norm_eq_abs,Q]
  apply (add_le_add le_rfl (norm_sub_le _ _)).trans
  rw [norm_smul,(J.unit ht).2,mul_one]
  linarith only [hl]

theorem scalar (v : Vec n) :
    |J.L b (J.column X δ e v b) - J.L a v| ≤ (12*budget M)*e*((1+2*M)*‖v‖) := by
  have hh := (h.channel v).scalar_err h.field.small.2 h.step h.cost_le
  simp only [J.start h.field] at hh
  have he := h.field.small.1
  have hb := budget_pos h.field.pos
  exact hh.trans (mul_le_mul_of_nonneg_left (h.input v) (by positivity))

theorem transverse (v : Vec n) :
    ‖J.Q b (J.column X δ e v b)‖ ≤ side (factor M) *
      (e*(2*((1+2*M)*‖v‖)) + tail (factor M) e a b * ‖J.Q a v‖) := by
  have hh := (h.channel v).side_err h.field.small.2 h.step
  simp only [J.start h.field] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.input v) (by norm_num : (0:ℝ) ≤ 2)) h.field.small.1.le) _)
    (side_pos (factor_pos h.field.pos)).le)

theorem aligned (v : Vec n) :
    let y := J.column X δ e v b
    ‖J.Q b y‖ ≤ side (factor M) * (e*|J.L b y| + tail (factor M) e a b * ‖J.Q a v‖) := by
  simpa only [J.start h.field] using (h.channel v).relative_err h.field.small.2
    (by linarith only [h.step])

theorem balanced (v : Vec n) :
    ‖J.column X δ e v b - J.L a v • J.V b‖ ≤
      (2*side (factor M)+12*budget M)*(1+2*M)*e*‖v‖ +
        side (factor M)*tail (factor M) e a b*‖J.Q a v‖ := by
  let y := J.column X δ e v b
  have hh : J.column X δ e v b - J.L a v • J.V b =
      J.Q b y + (J.L b y-J.L a v) • J.V b := by
    dsimp only [Q,y]
    rw [sub_smul]
    abel
  rw [hh]
  apply (norm_add_le _ _).trans
  rw [norm_smul,(J.unit (right_mem_Icc.mpr J.span.le)).2,mul_one,Real.norm_eq_abs]
  exact (add_le_add (h.transverse v) (h.scalar v)).trans_eq (by ring)

end Estimate

end Arc
end Passage
end ReturnLaws
