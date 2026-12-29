module

public import Statement
public import Proofs.EntranceUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact signed difference at the terminal entrance and propagation of the projection error -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

theorem Mixed.vector (h : P.Mixed δ e χ (P.reference δ e χ)) :
    weighted e (P.action e) (P.incoming δ e).y P.u -
      weighted e (P.action e) (P.reference δ e χ).2 P.u = P.amp δ e χ • P.r P.u := by
  let v := (P.incoming δ e).y P.u
  let w := (P.reference δ e χ).2 P.u
  have hz : P.proj w = P.proj v := h.2.2.1
  have he : v - w = P.l P.u (v-w) • P.r P.u := by
    rw [map_sub,sub_smul,← sub_eq_zero,sub_sub_sub_comm]
    exact sub_eq_zero.mpr hz.symm
  rw [weighted,weighted,← smul_sub,amp,← smul_smul]
  exact congrArg (Real.exp (-P.action e P.u/e) • ·) he

theorem Mixed.diff (h : P.Mixed δ e χ (P.reference δ e χ)) :
    (P.incoming δ e).y P.u - (P.reference δ e χ).2 P.u =
      Real.exp (P.action e P.u/e) • P.amp δ e χ • P.r P.u := by
  rw [← h.vector,weighted,weighted,← smul_sub,smul_smul,← Real.exp_add,neg_div,
    add_neg_cancel,Real.exp_zero,one_smul]

theorem Admissible.project_error (h : P.Admissible γ)
    (v : Vec n) (A B : ℝ) :
    P.proj (A • v - B • P.r P.u) = A • P.proj v := by
  rw [proj,proj,map_sub,map_smul,map_smul,(h.spectral h.u_mem).2.1.2.2,
    smul_eq_mul,smul_eq_mul,mul_one,sub_smul,sub_sub_sub_cancel_right,
    smul_sub,smul_smul]

def matchCost (M : ℝ) := 1+2*M*(1+M)

theorem matchCost_one (hm : 0 < M) : 1 ≤ matchCost M :=
  le_add_of_nonneg_right (by positivity)

theorem matchCost_pos (hm : 0 < M) : 0 < matchCost M :=
  one_pos.trans_le (matchCost_one hm)

namespace Plant
variable {R : Plant K D γ ρ}
namespace EndBox
variable (h : R.EndBox i δ e χ c M)
include h

theorem amp_error (k : ℝ) :
    let P := D i
    |P.amp δ e χ - k| ≤ matchCost M *
      ‖weighted e (P.action e) (P.incoming δ e).y P.u - k • P.r P.u‖ := by
  let P := D i
  let u := P.u
  let v := weighted e (P.action e) (P.incoming δ e).y u
  let w := weighted e (P.action e) (P.reference δ e χ).2 u
  let z := k • P.r u
  have hv : v-w = P.amp δ e χ • P.r u := h.chosen.vector
  have hw : ‖w‖ ≤ 2*M*‖P.proj (v-z)‖ := by
    unfold w v z weighted u
    rw [h.side.project_error,norm_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left (h.left h.chosen)
      (norm_nonneg _)).trans_eq (by ring)
  have he : ‖v-w-z‖ = |P.amp δ e χ - k| := by
    have hr : ‖P.r u‖ = 1 := (h.side.spectral h.side.u_mem).2.2
    rw [hv,show z = k • P.r u by rfl,← sub_smul,norm_smul,hr,mul_one,Real.norm_eq_abs]
  change |P.amp δ e χ-k| ≤ matchCost M*‖v-z‖
  rw [← he,sub_right_comm]
  have hm := h.pos
  exact (norm_sub_le _ _).trans ((add_le_add le_rfl
    (hw.trans (mul_le_mul_of_nonneg_left (h.frame.proj _) (by positivity)))).trans_eq
      (by unfold matchCost; ring))

theorem match_of {E : ℝ} (ha : (D i).ArrivalBound X δ e E C ξ) :
    (D i).Match X δ e χ E (matchCost M*C) ξ := by
  let P := D i
  let k := P.K X δ e E P.u
  let v := weighted e (P.action e) (P.incoming δ e).y P.u - k • P.r P.u
  have hv : ‖v‖ ≤ C*(e*|k|+slack ξ e) := ha
  have hm := matchCost_pos h.pos
  have hb := (mul_le_mul_of_nonneg_left hv hm.le).trans_eq (mul_assoc _ _ _).symm
  exact ⟨(le_mul_of_one_le_left (norm_nonneg v) (matchCost_one h.pos)).trans hb,
    (h.amp_error k).trans hb⟩

theorem amp_bound :
    let P := D i
    |P.amp δ e χ| ≤ matchCost M*‖weighted e (P.action e) (P.incoming δ e).y P.u‖ := by
  simpa only [sub_zero,zero_smul] using h.amp_error 0

end EndBox
end Plant

end Passage
end ReturnLaws
