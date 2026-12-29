module

public import Statement
public import Proofs.PassageMargin

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exponential margins for continuation through the entire intermediate interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
variable {f : ℝ → Vec n} {B u z : ℝ}

def slack (η e : ℝ) := Real.exp (-η/e)

theorem slack_pos (η e : ℝ) : 0 < slack η e := Real.exp_pos _

theorem slack_le (hη : 0 < η) (he : 0 < e) : slack η e ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) he.le)

theorem slack_pow (η e : ℝ) (k : ℕ) : slack η e ^ k = Real.exp (-(k*η)/e) := by
  rw [slack,← Real.exp_nat_mul]
  ring_nf

theorem slack_inv (η e : ℝ) : (slack η e)⁻¹ = Real.exp (η/e) := by
  rw [slack,← Real.exp_neg,← neg_div,neg_neg]

theorem slack_mono (he : 0 < e) (h : η ≤ ξ) : slack ξ e ≤ slack η e :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) he.le)

theorem slack_small (hη : 0 < η) (C : ℝ) (hr : 0 < r) :
    Small fun e => C*slack η e < r := by
  filter_upwards [ScaleLimit.linear hη C,Ioo_mem_nhdsGT hr] with e he hh
  exact he.trans_lt hh.2

theorem weighted_norm (e : ℝ) (g : ℝ → ℝ) (Y : ℝ → Vec n) (x : ℝ) :
    ‖weighted e g Y x‖ = Real.exp (-g x/e)*‖Y x‖ := by
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unweight (e : ℝ) (g : ℝ → ℝ) (Y : ℝ → Vec n) (x : ℝ) :
    ‖Y x‖ = Real.exp (g x/e)*‖weighted e g Y x‖ := by
  rw [weighted_norm,← mul_assoc,← Real.exp_add,← add_div,add_neg_cancel,zero_div,
    Real.exp_zero,one_mul]

def ceiling (η e : ℝ) := (slack η e ^ 2)⁻¹

def overhead (C M : ℝ) := C*(2+C*M)

theorem overhead_pos (hc : 0 < C) (hm : 0 < M) : 0 < overhead C M := by
  unfold overhead; positivity

structure Space (C M B η e : ℝ) : Prop where
  size : 0 < C
  width : 0 < M
  initial : 0 < B
  pos : 0 < η
  small : 0 < e
  room : (B+1)*slack η e < 1
  cost : overhead C M*M*slack η e ≤ e

theorem space (hc : 0 < C) (hm : 0 < M) (hb : 0 < B) (hη : 0 < η) :
    Small (Space C M B η) := by
  filter_upwards [ScaleLimit.pos,slack_small hη (B+1) one_pos,
    ScaleLimit.linear hη (overhead C M*M)] with e he ht hu
  exact ⟨hc,hm,hb,hη,he,ht,hu⟩

namespace Space
variable (h : Space C M B η e)
include h

theorem unit : slack η e ≤ 1 := slack_le h.pos h.small

theorem physical (hx : u ≤ -(8*η)) (hb : z ≤ ceiling η e) :
    Real.exp (u/e) * z ≤ slack η e^6 := by
  have hp := slack_pos η e
  have hv : Real.exp (u/e) ≤ slack η e^8 := by
    rw [slack_pow]
    norm_num
    exact div_le_div_of_nonneg_right hx h.small.le
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  unfold ceiling
  exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (slack η e ^ 2)⁻¹)).trans_eq
    (by field_simp)

theorem improve : Real.exp (η/e)*B + slack η e^2 < ceiling η e := by
  have hp := slack_pos η e
  have hz := h.initial
  rw [← slack_inv,ceiling,lt_inv_comm₀] <;> try positivity
  have hd := pow_le_of_le_one hp.le h.unit (show 4 ≠ (0:ℕ) by decide)
  field_simp
  linarith only [h.room,hd]

theorem enough : B < ceiling η e := by
  have he := Real.one_le_exp_iff.mpr (div_nonneg h.pos.le h.small.le)
  exact ((le_mul_of_one_le_left h.initial.le he).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans_lt h.improve

theorem contribution :
    1/e * (overhead C M * slack η e^3 * M) ≤ slack η e^2 := by
  have he := h.small
  rw [one_div,inv_mul_le_iff₀ he]
  exact (le_of_eq (by ring : overhead C M * slack η e^3 * M =
    (overhead C M*M*slack η e)*slack η e^2)).trans
      (mul_le_mul_of_nonneg_right h.cost (sq_nonneg _))
end Space

end Passage
end ReturnLaws
