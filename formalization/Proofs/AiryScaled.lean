module

public import Statement
public import Proofs.AiryDeterminant

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Normalization by the positive action at a simple turning point -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {i j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

/-- The integration parameter is η = h⁶. A fourth root measures distance
to a turning point, so that the local Airy argument is z/h⁴. -/
def fourth (z : ℝ) := Real.sqrt (Real.sqrt |z|)
def rise (z : ℝ) := if 0 ≤ z then arc (fourth z) else 0

theorem fourth_nonneg (z : ℝ) : 0 ≤ fourth z := Real.sqrt_nonneg _
theorem fourth_pow (z : ℝ) : fourth z ^ 4 = |z| := by
  rw [show 4 = 2*2 by rfl,pow_mul,fourth,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]

theorem fourth_cts : Continuous fourth := by unfold fourth; fun_prop

theorem fourth_pos {z : ℝ} (hz : z ≠ 0) : 0 < fourth z :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hz))

@[simp] theorem fourth_neg (z : ℝ) : fourth (-z) = fourth z := by simp [fourth]
@[simp] theorem fourth_zero : fourth 0 = 0 := by simp [fourth]
@[simp] theorem arc_zero : arc 0 = 0 := by simp [arc]
@[simp] theorem rise_zero : rise 0 = 0 := by simp [rise]

theorem fourth_four (hr : 0 ≤ r) : fourth (r^4) = r := by
  exact (pow_left_inj₀ (fourth_nonneg _) hr (by decide : (4:ℕ) ≠ 0)).mp
    ((fourth_pow _).trans (abs_of_nonneg (by positivity)))

theorem rise_four (hr : 0 ≤ r) : rise (r^4) = arc r := by
  rw [rise,ite_eq_left (by positivity),fourth_four hr]

@[simp] theorem rise_neg_four (r : ℝ) : rise (-r^4) = 0 := by
  rcases eq_or_ne r 0 with he|he
  · subst r; simp
  rw [rise,ite_eq_right (neg_neg_of_pos (by positivity : 0 < r^4)).not_ge]

theorem rise_cts : Continuous rise := by
  have hh : rise = fun x => arc (fourth (max x 0)) := by
    ext x
    unfold rise
    split_ifs with hx
    · rw [max_eq_left hx]
    simp [max_eq_right (le_of_not_ge hx)]
  rw [hh]
  unfold arc fourth
  fun_prop

theorem scaled_arc (r h : ℝ) : arc (r/h) = arc r / h^6 := by
  unfold arc
  rw [div_pow]; ring

theorem fourth_scale (x : ℝ) (hh : 0 < h) : fourth (x/h^4) = fourth x / h := by
  apply (pow_left_inj₀ (fourth_nonneg _) (div_nonneg (fourth_nonneg _) hh.le)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [fourth_pow,abs_div,abs_of_pos (pow_pos hh 4),div_pow,fourth_pow]

theorem rise_scale (x : ℝ) (hh : 0 < h) : rise (x/h^4) = rise x / h^6 := by
  simp only [rise,fourth_scale x hh,le_div_iff₀ (pow_pos hh 4),zero_mul,scaled_arc]
  split <;> simp

def aNorm (n : ℕ) (z : ℝ) := Real.exp (rise z) * ai n z
def bNorm (n : ℕ) (z : ℝ) := Real.exp (-rise z) * bi n z

def colA (n : ℕ) (h z : ℝ) := amp n h * aNorm n (z/h^4)
def colB (n : ℕ) (h z : ℝ) := amp n h * bNorm n (z/h^4)

end Airy
end ReturnLaws
