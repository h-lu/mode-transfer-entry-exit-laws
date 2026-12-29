module

public import Statement
public import Proofs.Triangle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Reversing and rescaling three ordered integrations -/

def nested (a b : ℝ) (f g k : ℝ → ℝ) :=
  ∫ x in a..b, f x * ∫ y in a..x, g y * ∫ t in a..y, k t

namespace nested
variable {a b s : ℝ} {f g k σ : ℝ → ℝ}

theorem middle (hab : a ≤ b) (cf : Continuous f) (cg : Continuous g) (ck : Continuous k) :
    nested a b f g k =
      ∫ y in a..b, (∫ x in y..b, f x) * (g y * ∫ t in a..y, k t) :=
  triangle_swap hab cf.continuousOn
    (cg.fun_mul (intervalIntegral.continuous_primitive ck.intervalIntegrable a)).continuousOn

theorem mirror (hab : a ≤ b) (cf : Continuous f) (cg : Continuous g) (ck : Continuous k) :
    nested a b f g k =
      nested (-b) (-a) (fun x => k (-x)) (fun x => g (-x)) (fun x => f (-x)) := by
  rw [middle hab cf cg ck,middle (neg_le_neg hab)
    (f := fun x => k (-x)) (g := fun x => g (-x)) (k := fun x => f (-x))
    (by fun_prop) (by fun_prop) (by fun_prop)]
  simp_rw [intervalIntegral.integral_comp_neg k,intervalIntegral.integral_comp_neg f,
    neg_neg]
  rw [← intervalIntegral.integral_comp_neg _ (a := a) (b := b)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [neg_neg]
  ring

theorem factors (a b p q r : ℝ) (f g k : ℝ → ℝ) :
    nested a b (fun x => p * f x) (fun y => q*g y) (fun t => r*k t) =
      p*q*r * nested a b f g k := by
  rw [nested,nested,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have hi : (∫ y in a..x, q*g y * ∫ t in a..y, r*k t) =
      q*r * ∫ y in a..x, g y * ∫ t in a..y, k t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [intervalIntegral.integral_const_mul]
    ring
  dsimp only
  rw [hi]
  ring

theorem scale (a b : ℝ)
    (h : ∀ (f : ℝ → ℝ) (x y : ℝ), (∫ t in x..y, f (σ t)) = s * ∫ v in σ x..σ y, f v)
    (f g k : ℝ → ℝ) :
    nested a b (fun x => f (σ x)) (fun x => g (σ x)) (fun x => k (σ x)) =
      s^3 * nested (σ a) (σ b) f g k := by
  let F := fun x => f x * ∫ y in σ a..x, g y * ∫ t in σ a..y, k t
  have he (x : ℝ) : f (σ x) * (∫ y in a..x, g (σ y) * ∫ t in a..y, k (σ t)) =
      s^2 * F (σ x) := by
    have hi (y : ℝ) : g (σ y) * (∫ t in a..y, k (σ t)) =
        s * (g (σ y) * ∫ t in σ a..σ y, k t) := by rw [h k,mul_left_comm]
    simp_rw [hi]
    rw [intervalIntegral.integral_const_mul,h (fun y => g y * ∫ t in σ a..y, k t)]
    unfold F
    ring
  rw [nested]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,h F,← mul_assoc,← pow_succ]
  rfl

end nested
end ReturnLaws
