module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform lower and upper bounds from a resolved leading term -/

namespace Leading

variable {E : Type*} [NormedAddCommGroup E] {x z : E} {a b r h : ℝ}

def factor (a r : ℝ) := max (2/a) (r+a/2)

theorem factor_pos (ha : 0 < a) (r : ℝ) : 0 < factor a r :=
  (div_pos (by norm_num : (0:ℝ) < 2) ha).trans_le (le_max_left _ _)

/-- A two-sided bound survives errors smaller than half the lower bound. -/
theorem bound (ha : 0 < a) (hh : 0 < h) (hl : a*h ≤ ‖z‖) (hu : ‖z‖ ≤ r*h)
    (hb : ‖x-z‖ ≤ b*h) (hsmall : b ≤ a/2) : Comparable (factor a r) ‖x‖ h := by
  have he := hb.trans (mul_le_mul_of_nonneg_right hsmall hh.le)
  have hz := norm_sub_norm_le z x
  rw [norm_sub_rev] at hz
  refine ⟨hh,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [he,hz,hl]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
    linarith only [hu,he,norm_sub_norm_le x z]

theorem mono {C C' x : ℝ} (hC : C ≤ C') (hcomp : Comparable C x h) (hx : 0 ≤ x) :
    Comparable C' x h :=
  ⟨hcomp.1,hcomp.2.1.trans (mul_le_mul_of_nonneg_right hC hx),
    hcomp.2.2.trans (mul_le_mul_of_nonneg_right hC hcomp.1.le)⟩

end Leading
end ReturnLaws
