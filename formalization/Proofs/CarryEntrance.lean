module

public import Statement
public import Proofs.CarryList
public import Proofs.MiddleThrough

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Starting on the leading line and ending at the true incoming section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

open Arc Prepared
variable {B N E : ℝ}

def IncidentBound (P : Passage n d m) (δ e l E B : ℝ) :=
  let x := P.a+l
  |E| ≤ B ∧ ‖weighted e P.S (P.incoming δ e).y x -
    E • P.regularMap δ x P.a (P.r P.a)‖ ≤ B * (e * |E|)

def ArrivalBound (P : Passage n d m) (X : ℝ → ℝ) (δ e E C ξ : ℝ) :=
  let k := P.K X δ e E P.u
  ‖weighted e (P.action e) (P.incoming δ e).y P.u - k • P.r P.u‖ ≤
    C * (e * |k| + slack ξ e)

theorem IncidentBound.approx (h : P.IncidentBound δ e l E B)
    (hB : 0 < B) (hp : P.EntrySide γ) (hl : P.Short X l)
    (hM : P.LinearStage X δ e M N) (hv : P.Rate e η) (ξ : ℝ) :
    let x := P.a+l
    Approx e ξ 0 (B*maxCarry M) (E * P.scalar δ x P.a)
      (weighted e (P.action e) (P.incoming δ e).y x) (P.r x) := by
  intro x
  have he := hM.data.small.1
  have hm := max_pos M
  have hs := hl.regular hp
  have ha := hl.start_mem.1
  have hh := hM.scalars ha hs
  have hx : P.action e x = P.S x := hv.regular hp ha hs
  have hc := P.scalar_pos δ x P.a
  refine ⟨mul_pos hB hm,?_,?_⟩
  · rw [zero_div,Real.exp_zero,mul_one,abs_mul,abs_of_pos hc]
    exact mul_le_mul h.1 hh.1 hc.le hB.le
  have ht := h.2
  rw [hp.regular_line (hs (left_mem_Icc.mpr ha)),smul_smul] at ht
  rw [weighted,hx,abs_mul,abs_of_pos hc,mul_add]
  apply ht.trans
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (mul_pos hB hm).le (slack_pos _ _).le))
  have hu := Transfer.spend_inverse hc hB.le hh.2 le_rfl
  exact (mul_le_mul_of_nonneg_right hu (mul_nonneg he.le (abs_nonneg E))).trans_eq (by ring)

theorem Through.compare_u (h : P.Through X δ e l C ξ) (hl : P.Short X l) :
    let z := weighted e (P.action e) (P.incoming δ e).y
    ‖z P.u - P.V X δ e P.u (P.a+l) (z (P.a+l))‖ ≤ C * slack ξ e := by
  have hh := h.2.2 _ (right_mem_Icc.mpr hl.section_lt.le)
  exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _))).trans hh

theorem Prepared.finish {c ζ : ℝ} (h : P.Prepared X δ e γ ξ η L) (hl : P.Short X l)
    (hb : P.IncidentBound δ e l E B) (hB : 0 < B)
    (hM : P.LinearStage X δ e M N) (hv : P.Rate e η)
    (ht : P.Through X δ e l c ζ) (hc : 0 < c) (hL : 0 < L) :
    P.ArrivalBound X δ e E (c + total L m (B*maxCarry M)) (min ζ (ξ-count m*η)) := by
  have ha := hb.approx hB h.side hl hM hv ξ
  have hh := h.signed (left_mem_Icc.mpr h.side.uv) hl.start_mem (hl.regular h.side)
    hl.next ha
  have hz := ht.compare_u hl
  have he := h.small.1
  let k := P.K X δ e E P.u
  have hk : 0 ≤ e*|k| := mul_nonneg he.le (abs_nonneg _)
  have hp := total_pos hL (mul_pos hB (max_pos M)) m
  unfold ArrivalBound
  dsimp only
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hz.trans ?_) (hh.err.trans ?_))
  · exact mul_le_mul_of_nonneg_left ((slack_mono he (min_le_left ..)).trans
      (le_add_of_nonneg_left hk)) hc.le
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (slack_mono he (min_le_right ..))) hp.le

end Passage
end ReturnLaws
