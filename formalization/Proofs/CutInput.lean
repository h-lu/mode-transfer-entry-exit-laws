module

public import Statement
public import Proofs.GapPhysical

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Separating the component killed by transport across the first end interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Arc
variable {J : P.Arc a b} {N : ℝ} {v : Vec n} {f : ℝ → Vec n}
open Channel

variable (h : J.Estimate X δ e M)

def measured (J : P.Arc a b) (X : ℝ → ℝ) (δ e : ℝ) (v : Vec n) :=
  J.L b (J.column X δ e v b)

theorem measured_zero (J : P.Arc a b) (X : ℝ → ℝ) (δ e : ℝ) (v : Vec n)
    (hp : 0 < J.measured X δ e (J.V a)) :
    let c := J.measured X δ e v / J.measured X δ e (J.V a)
    J.L b (J.column X δ e (v - c • J.V a) b) = 0 := by
  dsimp only
  have hh : ∀ c : ℝ, J.measured X δ e (v - c • J.V a) =
      J.measured X δ e v - c * J.measured X δ e (J.V a) := by
    intro c
    simp only [measured,column,map_sub,map_smul,smul_sub,smul_eq_mul]
    ring
  change J.measured X δ e _ = _
  rw [hh,div_mul_cancel₀ _ hp.ne',sub_self]

def loss (M : ℝ) := 12*budget M*(1+2*M)
def drift (M : ℝ) := 2*(1+M)*loss M
def inputCost (M : ℝ) := M + drift M

theorem loss_pos (hm : 0 < M) : 0 < loss M := by
  have := budget_pos hm
  unfold loss
  positivity

theorem drift_pos (hm : 0 < M) : 0 < drift M := by
  have := loss_pos hm
  unfold drift
  positivity

theorem input_pos (hm : 0 < M) : 0 < inputCost M := add_pos hm (drift_pos hm)

namespace Estimate
include h

theorem measured_error (v : Vec n) :
    |J.measured X δ e v - J.L a v| ≤ loss M*e*‖v‖ :=
  (h.scalar v).trans_eq (by unfold loss; ring)

theorem denominator (ht : loss M*e ≤ 1/2) :
    1/2 ≤ J.measured X δ e (J.V a) := by
  have hv := J.unit (left_mem_Icc.mpr J.span.le)
  have hh := h.measured_error (J.V a)
  rw [hv.2,hv.1.2.2,mul_one] at hh
  linarith only [(abs_le.mp (hh.trans ht)).1]

theorem ratio (ht : loss M*e ≤ 1/2) (v : Vec n) :
    let c := J.measured X δ e v / J.measured X δ e (J.V a)
    |c - J.L a v| ≤ drift M*e*‖v‖ ∧ |c| ≤ inputCost M*‖v‖ := by
  have hu := J.unit (left_mem_Icc.mpr J.span.le)
  have h₀ := h.measured_error (J.V a)
  rw [hu.2,hu.1.2.2,mul_one] at h₀
  have hl := (J.L a).le_of_opNorm_le (h.bounds.data (left_mem_Icc.mpr J.span.le)).1 v
  rw [Real.norm_eq_abs] at hl
  have hd := h.denominator ht
  have hp : 0 < J.measured X δ e (J.V a) := (by norm_num : (0:ℝ)<1/2).trans_le hd
  have he := h.field.small.1
  have hm := h.field.pos
  have hd' := drift_pos hm
  let c := J.measured X δ e v / J.measured X δ e (J.V a)
  have hc : |c - J.L a v| ≤ drift M*e*‖v‖ := by
    unfold c
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ drift M*e*‖v‖))
    have hi : J.measured X δ e v - J.L a v * J.measured X δ e (J.V a) =
        J.measured X δ e v - J.L a v - J.L a v * (J.measured X δ e (J.V a)-1) := by ring
    rw [mul_comm (J.measured X δ e (J.V a)) (J.L a v),hi]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add (h.measured_error v) (mul_le_mul hl h₀ (abs_nonneg _)
      (by positivity))).trans_eq (by unfold drift; ring)
  refine ⟨hc,?_⟩
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.field.small.2 hd'.le)
    (norm_nonneg v)
  change |c| ≤ _
  unfold inputCost
  linarith only [hh,hl,(abs_sub_abs_le_abs_sub c (J.L a v)).trans hc]

theorem left (ht : loss M * e ≤ 1/2) (v : Vec n) :
    ∃ c : ℝ, |c - J.L a v| ≤ drift M*e*‖v‖ ∧ |c| ≤ inputCost M*‖v‖ ∧
      ‖plain P X δ e b a (v - c • J.V a)‖ ≤
        filterCost M*(1+inputCost M) * tail (factor M) e a b * ‖v‖ := by
  have hu := J.unit (left_mem_Icc.mpr J.span.le)
  have hp := (by norm_num : (0:ℝ)<1/2).trans_le (h.denominator ht)
  let c := J.measured X δ e v / J.measured X δ e (J.V a)
  obtain ⟨hc,hc'⟩ := h.ratio ht v
  refine ⟨c,hc,hc',?_⟩
  have hh : ‖v - c • J.V a‖ ≤ (1+inputCost M)*‖v‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,hu.2,mul_one,add_mul,one_mul]
    exact add_le_add le_rfl hc'
  apply (h.suppressed _ (J.measured_zero X δ e v hp)).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (tail_pos _ _ _ _).le) (filter_pos h.field.pos).le).trans_eq (by ring)
end Estimate

end Arc
end Passage
end ReturnLaws
