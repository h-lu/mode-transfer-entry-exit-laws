module

public import Statement
public import Proofs.CarryVector
public import Proofs.CutData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Common bounds for regular pieces and cuts in their actual normalization -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}

variable {μ B G : ℝ} {p q' : Vec n}
namespace Transfer
open Arc
variable {N : ℝ}

theorem spend_inverse {c U : ℝ} (hc : 0 < c) (hu : 0 ≤ U) (hi : c⁻¹ ≤ B)
    (hl : U*B ≤ L) : U ≤ L*c := by
  rw [← div_le_iff₀ hc,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hi hu).trans hl

theorem regular (hp : P.EntrySide γ) (h : P.LinearStage X δ e M N)
    (hv : P.Rate e η) (hd : P.LinearData X δ e C ξ) (hc : 0 < C) (hη : 0 < η)
    (hL : maxCarry M ≤ L) (hu : LinearStage.bound M * maxCarry M ≤ L)
    (hw : C * maxCarry M ≤ L) (hab : a ≤ b) (hs : Icc a b ⊆ P.regularSet) :
    Transfer e ξ η L (P.scalar δ b a) (P.V X δ e b a) (P.r a) (P.r b) := by
  have hm := h.data.pos
  have hl := (max_pos M).trans_le hL
  have hx := P.scalar_pos δ b a
  have ha := hs (left_mem_Icc.mpr hab)
  have hb := hs (right_mem_Icc.mpr hab)
  have hn := h.scalars hab hs
  have he := h.data.small.1
  have hs' := slack_pos ξ e
  rw [hv.regular_map hp hab hs]
  refine ⟨hl,?_,?_,?_⟩
  · rw [abs_of_pos hx]
    exact (hn.1.trans hL).trans (le_mul_of_one_le_right hl.le
      (Real.one_le_exp_iff.mpr (div_pos hη he).le))
  · rw [abs_of_pos hx,mul_add]
    exact ((h.uniform hab hs).trans (spend_inverse hx (LinearStage.positive hm).le hn.2 hu)).trans
      (le_add_of_nonneg_right (mul_pos hl hs').le)
  have hg := (hd.2.2.2.1 _ ha.1 _ ⟨hab,hb.1.2⟩ hs).2
  rw [hp.regular_line ha] at hg
  rw [abs_of_pos hx,mul_add,mul_left_comm L e]
  apply hg.trans
  rw [mul_comm C]
  exact (mul_le_mul_of_nonneg_left (spend_inverse hx hc.le hn.2 hw) he.le).trans
    (le_add_of_nonneg_right (mul_pos hl hs').le)

theorem rank_norm {w : Row n} (hq : ‖q'‖ = 1) (hw : ‖w‖ ≤ M) (G : ℝ) :
    ‖G • outer q' w‖ ≤ M*|G| := by
  have hm := (norm_nonneg _).trans hw
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖G • w v • q'‖ ≤ _
  rw [norm_smul,norm_smul,hq,mul_one,Real.norm_eq_abs,mul_comm M,mul_assoc]
  exact mul_le_mul_of_nonneg_left (w.le_of_opNorm_le hw _) (abs_nonneg _)

theorem across (hp : P.EntrySide γ) (h : P.LinearStage X δ e M N)
    (hd : P.LinearData X δ e C ξ) (hc : 0 < C) (hL : C+M ≤ L)
    (hu : OnPairs P.a P.v fun s t => ‖P.V X δ e t s‖ ≤ Real.exp (η/e)) (j : Fin m) :
    Transfer e ξ η L (P.factor X δ e j)
      (P.V X δ e (P.right j) (P.left j)) (P.r (P.left j)) (P.r (P.right j)) := by
  let R := P.V X δ e (P.right j) (P.left j)
  let w := P.l (P.left j)
  let p := P.r (P.left j)
  let q := P.r (P.right j)
  let G := P.factor X δ e j
  have hm := h.data.pos
  have hl := (add_pos hc hm).trans_le hL
  obtain ⟨hw,hz,hp₀⟩ := h.row _ (hp.left j)
  obtain ⟨h₀,_,hq⟩ := h.row _ (hp.right j)
  have hs := slack_pos ξ e
  have he := h.data.small
  have hr : ‖R - G • outer q w‖ ≤ C*(e*|G| + slack ξ e) := hd.2.2.2.2 j
  refine ⟨hl,?_,?_,?_⟩
  · have hb : ‖R p‖ ≤ Real.exp (η/e) := by
      apply (R.le_of_opNorm_le
        (hu _ (hp.left j).1 _ ⟨(hp.cuts j).2.1.le,(hp.right j).1.2⟩) p).trans
      rw [show ‖p‖ = 1 from hp₀,mul_one]
    rw [← Real.norm_eq_abs]
    exact ((P.l (P.right j)).le_of_opNorm_le_of_le h₀ hb).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · apply (norm_le_norm_sub_add R (G • outer q w)).trans
    apply (add_le_add hr (rank_norm hq hw G)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hL (add_nonneg (abs_nonneg _) hs.le))
    change _ ≤ (C+M)*(|G|+_)
    linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg G) he.2) hc.le,
      mul_nonneg hm.le hs.le]
  have hh := (R - G • outer q w).le_of_opNorm_le hr p
  change ‖R p - G • w p • q‖ ≤ _ at hh
  rw [show w p = 1 from hz.2.2,one_smul,show ‖p‖ = 1 from hp₀,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg (mul_nonneg he.1.le (abs_nonneg _)) hs.le))

end Transfer

end Passage
end ReturnLaws
