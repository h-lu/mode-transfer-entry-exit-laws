module

public import Statement
public import Proofs.PassageForce
public import Proofs.EntryBand

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two-sided scalar bounds and uniform control on regular subintervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
open Arc
namespace LinearStage
variable (h : P.LinearStage X δ e M r)

def bound (M : ℝ) := 1 + maxCarry M*M + 2*endCost M

theorem positive (hm : 0 < M) : 0 < bound M := by
  have := max_pos M
  have := cost_positive hm
  unfold bound
  positivity

theorem max_large (hm : 0 < M) : 1 ≤ maxCarry M :=
  Real.one_le_exp_iff.mpr (by positivity)

include h

theorem scalars (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    P.scalar δ b a ≤ maxCarry M ∧ (P.scalar δ b a)⁻¹ ≤ maxCarry M := by
  rcases hab.eq_or_lt with rfl|hab
  · simp [scalar,max_large h.data.pos]
  obtain ⟨J,hj,_,_,_,hc⟩ := h.piece hab hs
  unfold scalar
  rw [← hc]
  exact hj.carry_bounds

theorem maps (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    ‖P.regularMap δ b a‖ ≤ maxCarry M*M := by
  have hm := h.data.pos
  have hv := (h.row _ (hs (right_mem_Icc.mpr hab))).2.2
  have hw := (h.row _ (hs (left_mem_Icc.mpr hab))).1
  have hp := max_pos M
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  change ‖P.scalar δ b a • P.l a v • P.r b‖ ≤ _
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (P.scalar_pos _ _ _).le,hv,mul_one,mul_assoc]
  exact mul_le_mul (h.scalars hab hs).1 ((P.l a).le_of_opNorm_le hw v) (norm_nonneg _) hp.le

theorem uniform (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    ‖plain P X δ e b a‖ ≤ bound M := by
  have hm := h.data.pos
  have hi := cost_positive hm
  have hk := max_pos M
  rcases hab.eq_or_lt with rfl|hab
  · have hz : plain P X δ e a a = 1 := by
      simp [plain,normEvol,h.data.flow.self (hs (left_mem_Icc.mpr le_rfl)).1]
    rw [hz]
    apply le_trans (show ‖(1:Op n)‖ ≤ 1 from
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by rw [one_mul]; exact le_rfl))
    unfold bound
    exact (le_add_of_nonneg_right (mul_pos hk hm).le).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨J,hj,_,_,hp,_⟩ := h.piece hab hs
  have he := h.data.small
  have ht : tail (Arc.factor M) e a b ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (decay_pos (factor_pos hm)).le) (sub_nonneg.mpr hab.le)) he.1.le)
  have hb := hj.gap
  rw [hp] at hb
  apply (norm_le_norm_sub_add _ (P.regularMap δ b a)).trans
  apply le_trans (add_le_add hb (h.maps hab.le hs))
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left (add_le_add he.2 ht) hi.le]
end LinearStage

end Passage
end ReturnLaws
