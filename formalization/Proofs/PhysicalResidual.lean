module

public import Statement
public import Proofs.GradeBounded

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Strict slack and the projected relative error -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

/-- Project a precision estimate onto the signed endpoint tests. The power of
α cancels before comparison with the exponential remainder. -/
theorem Accuracy.scalar (h : G.Accuracy k R₀ C₀ depth R CK N D₀ S u v)
    (hc : G.Corridor k a b l R₀ C₀ U V S) (he : G.Ends a b l u v)
    (ht : G.test S.ξ u v (G.Tstar S.ξ u v) = 1) :
    |G.tested k R₀ C₀ S u v - G.B k S u v R * G.central k R₀ C₀ R CK S| ≤
      U^2 * D₀ * (|G.B k S u v R * G.central k R₀ C₀ R CK S| * S.η +
        Real.exp (-depth/S.η)) := by
  have ha := pow_pos hc.alpha (k-1)
  have hh := (hc.test_bound he _).trans
    (mul_le_mul_of_nonneg_left h.2.2.2.2.1 (sq_nonneg U))
  rw [test,sub_apply,map_sub,approx,smul_apply,map_smul,smul_eq_mul,← test,← test,ht,mul_one] at hh
  rw [tested,div_sub' ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha,← mul_assoc (S.α^(k-1))]
  exact hh.trans_eq (by ring)

theorem below_depth (he : 0 < η) (hT : T ≠ 0) (hl : loss η T ≤ ↑(depth-κ))
    (hs : Real.exp (-κ/η) ≤ η) : Real.exp (-depth/η) ≤ η * |T| := by
  simp only [loss,hT,↓reduceIte,WithTop.coe_le_coe] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (abs_nonneg T))
  rw [← Real.exp_log (abs_pos.mpr hT),← Real.exp_add,Real.exp_le_exp,div_le_iff₀ he,
    add_mul,div_mul_cancel₀ _ he.ne']
  linarith only [hl]

theorem relative_test (he : 0 < η) (hd : 0 < D₀) (hs : 4*D₀*η ≤ 1/2)
    (ht : Real.exp (-depth/η) ≤ η * |T|)
    (hr : |T-B| ≤ D₀*(|B| * η + Real.exp (-depth/η))) :
    |B-T| ≤ 4*D₀*η*|T| := by
  have ha := abs_sub_le B T 0
  rw [sub_zero,sub_zero] at ha
  rw [abs_sub_comm] at hr
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right ha he.le) ht) hd.le
  have hl := mul_le_mul_of_nonneg_right hs (abs_nonneg (B-T))
  have hx := mul_nonneg (mul_pos hd he).le (abs_nonneg T)
  linarith only [hr,hh,hl,hx]

end Graded
end ReturnLaws
