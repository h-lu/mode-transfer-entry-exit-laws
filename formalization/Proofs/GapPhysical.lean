module

public import Statement
public import Proofs.GapEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Reconstruction in the normalization by the actual leading real part -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Arc
variable {J : P.Arc a b} {N : ℝ} {v : Vec n} {f : ℝ → Vec n}
open Channel



def plain (P : Passage n d m) (X : ℝ → ℝ) (δ e b a : ℝ) :=
  normEvol (P.A X δ e) P.lam e b a

def carry (J : P.Arc a b) (δ : ℝ) := Real.exp (∫ x in a..b, J.c δ x)
def lead (J : P.Arc a b) (δ : ℝ) := J.carry δ • outer (J.V b) (J.L a)

def maxCarry (M : ℝ) := Real.exp (2*M^2*M)
def size (M : ℝ) := (2*side (factor M)+12*budget M)*(1+2*M)
def endCost (M : ℝ) := maxCarry M * (size M + side (factor M)*(1+2*M))

theorem max_pos (M : ℝ) : 0 < maxCarry M := Real.exp_pos _

theorem cost_positive (hm : 0 < M) : 0 < endCost M := by
  have hs := side_pos (factor_pos hm)
  have hb := budget_pos hm
  have hc := max_pos M
  unfold endCost size
  positivity

theorem carry_pos (J : P.Arc a b) (δ : ℝ) : 0 < J.carry δ := Real.exp_pos _

theorem undo (J : P.Arc a b) (X : ℝ → ℝ) (δ e : ℝ) (v : Vec n) :
    J.carry δ • J.column X δ e v b = plain P X δ e b a v := by
  rw [column,carry,discount,smul_smul,div_one,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  rfl

theorem lead_apply (J : P.Arc a b) (δ : ℝ) (v : Vec n) :
    J.lead δ v = J.carry δ • J.L a v • J.V b := rfl

theorem Q_smul (J : P.Arc a b) (t c : ℝ) (y : Vec n) :
    J.Q t (c • y) = c • J.Q t y := by
  rw [Q,Q,map_smul,smul_eq_mul,mul_smul,smul_sub]

namespace Estimate
variable (h : J.Estimate X δ e M)
include h

theorem carry_bounds :
    J.carry δ ≤ maxCarry M ∧ (J.carry δ)⁻¹ ≤ maxCarry M := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := J.c δ) (C := 2*M^2) (by
      rw [uIoc_of_le J.span.le]
      exact fun x ht => by rw [Real.norm_eq_abs]; exact h.bounds.transport h.field (Ioc_subset_Icc_self ht))
  rw [abs_of_nonneg (sub_nonneg.mpr J.span.le),Real.norm_eq_abs] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left h.width (by positivity))
  rw [carry,← Real.exp_neg,maxCarry,Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨(abs_le.mp hb).2,neg_le.mp (abs_le.mp hb).1⟩

theorem vector (v : Vec n) :
    ‖plain P X δ e b a v - J.lead δ v‖ ≤
      J.carry δ * (size M * e * ‖v‖ + side (factor M)*tail (factor M) e a b*‖J.Q a v‖) := by
  rw [← J.undo,lead_apply,← smul_sub,norm_smul,Real.norm_of_nonneg (J.carry_pos δ).le]
  exact mul_le_mul_of_nonneg_left (h.balanced v) (J.carry_pos _).le

theorem input_Q (v : Vec n) : ‖J.Q a v‖ ≤ (1+2*M)*‖v‖ :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (h.input v)

theorem gap :
    ‖plain P X δ e b a - J.lead δ‖ ≤ endCost M * (e + tail (factor M) e a b) := by
  have hm := h.field.pos
  have hs := side_pos (factor_pos hm)
  have ht := tail_pos (factor M) e a b
  have he := h.field.small.1
  have hp := J.carry_pos δ
  have ho := cost_positive hm
  have hc := max_pos M
  have hz : 0 < size M := by
    have := budget_pos hm
    unfold size; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [sub_apply]
  apply (h.vector v).trans
  apply le_trans (mul_le_mul h.carry_bounds.1
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.input_Q v)
      (by positivity : 0 ≤ side (factor M)*tail (factor M) e a b))) (by positivity) hc.le)
  unfold endCost
  linarith only [show 0 ≤ maxCarry M * size M * tail (factor M) e a b * ‖v‖ by positivity,
    show 0 ≤ maxCarry M * side (factor M) * (1+2*M) * e * ‖v‖ by positivity]

theorem leading :
    ‖plain P X δ e b a (J.V a) - J.lead δ (J.V a)‖ ≤ endCost M*e := by
  have hv := J.unit (left_mem_Icc.mpr J.span.le)
  have hz : J.Q a (J.V a) = 0 := by rw [Q,hv.1.2.2,one_smul,sub_self]
  have hh := h.vector (J.V a)
  rw [hv.2,hz,norm_zero,mul_one,mul_zero,add_zero,← mul_assoc] at hh
  have hm := h.field.pos
  have hs := side_pos (factor_pos hm)
  have hc := max_pos M
  have hz' : 0 < size M := by
    have := budget_pos hm
    unfold size; positivity
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h.carry_bounds.1 (le_add_of_nonneg_right (by positivity)) hz'.le hc.le)
    h.field.small.1.le)

end Estimate

def filterCost (M : ℝ) := side (factor M) * (1 + maxCarry M * (1+2*M))

theorem filter_pos (hm : 0 < M) : 0 < filterCost M := by
  have hs := side_pos (factor_pos hm)
  have hc := max_pos M
  unfold filterCost
  positivity

theorem Estimate.right (h : J.Estimate X δ e M) (v : Vec n) :
    let y := plain P X δ e b a v
    ‖J.Q b y‖ ≤ filterCost M * (e*|J.L b y| + tail (factor M) e a b * ‖v‖) := by
  dsimp only
  rw [← J.undo,Q_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (J.carry_pos δ),
    norm_smul,Real.norm_of_nonneg (J.carry_pos δ).le]
  have hm := h.field.pos
  have hs := side_pos (factor_pos hm)
  have ht := tail_pos (factor M) e a b
  have he := h.field.small.1
  have hp := J.carry_pos δ
  have hc := max_pos M
  have hv := mul_le_mul h.carry_bounds.1 (h.input_Q v) (norm_nonneg _) hc.le
  apply (mul_le_mul_of_nonneg_left (h.aligned v) hp.le).trans
  unfold filterCost
  set z := J.column X δ e v b
  linarith only [mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ side (factor M)*tail (factor M) e a b),
    show 0 ≤ side (factor M)*tail (factor M) e a b*‖v‖ by positivity,
    show 0 ≤ side (factor M)*maxCarry M*(1+2*M)*e*(J.carry δ*|J.L b z|) by positivity]

theorem Estimate.suppressed (h : J.Estimate X δ e M) (v : Vec n)
    (hz : J.L b (J.column X δ e v b) = 0) :
    ‖plain P X δ e b a v‖ ≤ filterCost M * (tail (factor M) e a b * ‖v‖) := by
  have hh := h.right v
  have hu : J.L b (plain P X δ e b a v) = 0 := by
    rw [← J.undo,map_smul,hz,smul_zero]
  simpa only [Q,hu,zero_smul,sub_zero,abs_zero,mul_zero,zero_add] using hh

end Arc
end Passage
end ReturnLaws
