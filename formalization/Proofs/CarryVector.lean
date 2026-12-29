module

public import Statement
public import Proofs.MiddleScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A two-term error estimate for one signed transfer, allowing zero factors -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}
variable {l : List (Fin m)} {A : Op n} {E : ℝ} {T : Fin m → ℝ}

variable {μ B G : ℝ} {p q' : Vec n}
/-- Growth up to exp(μ/e) is charged against the available decay ξ. -/
structure Approx (e ξ μ C E : ℝ) (v p : Vec n) : Prop where
  pos : 0 < C
  size : |E| ≤ C * Real.exp (μ/e)
  err : ‖v - E • p‖ ≤ C * (e*|E| + slack (ξ-μ) e)

structure Transfer (e ξ η L G : ℝ) (A : Op n) (p q' : Vec n) : Prop where
  pos : 0 < L
  size : |G| ≤ L * Real.exp (η/e)
  bound : ‖A‖ ≤ L * (|G| + slack ξ e)
  line : ‖A p - G • q'‖ ≤ L * (e*|G| + slack ξ e)

namespace Approx

def advance (C L : ℝ) := L*(C+1) + L*(C*L+C*C+2*C)

theorem advance_pos (hc : 0 < C) (hl : 0 < L) : 0 < advance C L := by
  unfold advance; positivity

theorem spend (h : |E| ≤ C * Real.exp (μ/e)) :
    |E| * slack ξ e ≤ C * slack (ξ-μ) e := by
  apply (mul_le_mul_of_nonneg_right h (slack_pos ξ e).le).trans_eq
  rw [slack,slack,mul_assoc,← Real.exp_add,← add_div]
  ring_nf

theorem accumulate (he : e ∈ Ioc 0 1) (hx : 0 < ξ) (hη : 0 < η)
    (hc : 0 < C) (hl : 0 < L)
    (hE : |E| ≤ C * Real.exp (μ/e)) (hG : |G| ≤ L * Real.exp (η/e)) :
    L*(|G|+slack ξ e)*(C*(e*|E|+slack (ξ-μ) e)) + |E| *(L*(e*|G|+slack ξ e)) ≤
      advance C L*(e*|E*G| + slack (ξ-(μ+η)) e) := by
  let s := slack (ξ-(μ+η)) e
  have hs : slack (ξ-μ) e ≤ s := slack_mono he.1 (by linarith)
  have ht := (spend (ξ := ξ) hE).trans (mul_le_mul_of_nonneg_left hs hc.le)
  have hu := spend (ξ := ξ-μ) hG
  rw [sub_sub] at hu
  have hv : e * (|E| * slack ξ e) ≤ C*s :=
    (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (slack_pos _ _).le) he.2).trans ht
  have hw := (mul_le_of_le_one_left (slack_pos (ξ-μ) e).le (slack_le hx he.1)).trans hs
  have hz : 0 ≤ L*(C*L+C*C+2*C)*(e*|E| *|G|) := by have := he.1; positivity
  have hb : 0 ≤ L*(C+1)*s := by have : 0 < s := slack_pos ..; positivity
  have hp := mul_pos hl hc
  unfold advance
  rw [abs_mul]
  unfold s at ht hv hb
  linarith only [hz,hb,mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_left hw hp.le]

theorem step (h : Approx e ξ μ C E v p) (f : Transfer e ξ η L G A p q')
    (he : e ∈ Ioc 0 1) (hx : 0 < ξ) (hη : 0 < η) :
    Approx e ξ (μ+η) (advance C L) (E*G) (A v) q' := by
  have hc := h.pos
  have hl := f.pos
  refine ⟨advance_pos hc hl,?_,?_⟩
  · rw [abs_mul,add_div,Real.exp_add]
    apply (mul_le_mul h.size f.size (abs_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold advance
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [mul_comm C L]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hl.le
  have eq : A v - (E*G) • q' = A (v - E • p) + E • (A p - G • q') := by
    rw [map_sub,map_smul,smul_sub,smul_smul]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (A.le_of_opNorm_le_of_le f.bound h.err)
    (mul_le_mul_of_nonneg_left f.line (abs_nonneg _))).trans
      (accumulate he hx hη hc hl h.size f.size)

end Approx

end Passage
end ReturnLaws
