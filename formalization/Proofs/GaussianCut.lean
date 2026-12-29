module

public import Statement
public import Proofs.GaussianOrder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Finite sections and both signs of the moving offset -/

namespace Gaussian
variable {a b c x y z h : ℝ}

theorem truncate {F : ℝ → ℝ} {C : ℝ} (hF : Integrable F) 
    (hb : ∀ x, 0 ≤ F x ∧ F x ≤ C * φ x) :
    0 ≤ (∫ t, F t) - (∫ t in a..b, F t) ∧
    (∫ t, F t) - (∫ t in a..b, F t) ≤ C * (G a + Q b) := by
  have eq : (∫ t, F t) - (∫ t in a..b, F t) =
      (∫ t in Iic a, F t) + (∫ t in Ioi b, F t) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := b) hF.integrableOn hF.integrableOn,
      ← intervalIntegral.integral_Iic_sub_Iic hF.integrableOn hF.integrableOn]
    ring
  rw [eq,mul_add,G,Q,← integral_const_mul,← integral_const_mul]
  refine ⟨add_nonneg (integral_nonneg (fun t => (hb t).1))
    (integral_nonneg (fun t => (hb t).1)),?_⟩
  exact add_le_add (integral_mono hF.integrableOn (integrable.const_mul _).integrableOn
    (fun t => (hb t).2)) (integral_mono hF.integrableOn
      (integrable.const_mul _).integrableOn (fun t => (hb t).2))

structure Cut (h z a b : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1/2
  window : |z| ≤ 1/h/4
  left : a ≤ -(1/h)
  right : 1/h ≤ b

theorem far (hh : 0 < h) (hs : h ≤ 1/2) (h₁ : 1/h/2 ≤ x) (h₂ : 3*|z| ≤ x) :
    Real.exp (z^2) * Q x ≤ 16*h^2 := by
  have hx : 1 ≤ x := by
    have hh' : 2 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith)
    linarith
  have h₃ : z^2 ≤ x^2/4 := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 3*|z|) h₂ 2
    rw [mul_pow,sq_abs] at ht
    nlinarith
  apply (mul_le_mul_of_nonneg_left (Q_le hx) (Real.exp_pos _).le).trans
  rw [φ,← Real.exp_add]
  have hd : 1 ≤ 2*x*h := (div_le_iff₀ hh).mp (by linarith)
  have hr : 1 ≤ 16*h^2 * Real.exp (-(z^2 + -x^2/2)) := by
    have h₄ := Real.add_one_le_exp (-(z^2 + -x^2/2))
    have h₅ := mul_le_mul_of_nonneg_left
      (show x^2/4 ≤ Real.exp (-(z^2 + -x^2/2)) by linarith) (by positivity : 0 ≤ 16*h^2)
    nlinarith only [h₅,pow_le_pow_left₀ zero_le_one hd 2]
  rwa [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hr

namespace Cut
variable (r : Cut h z a b)
include r

theorem large : 2 ≤ 1/h := (le_div_iff₀ r.pos).mpr (by linarith [r.small])

theorem ab : a ≤ b := by linarith [r.left,r.right,r.large]

theorem right_tail (hx : 1/h-|z| ≤ x) : Real.exp (z^2) * Q x ≤ 16*h^2 :=
  far r.pos r.small (by linarith [r.window,r.large]) (by linarith [r.window])

theorem left_tail (hx : x ≤ -(1/h)+|z|) : Real.exp (z^2) * G x ≤ 16*h^2 := by
  simpa only [← G_neg,neg_neg] using r.right_tail (x := -x) (by linarith)

omit r in
theorem remove_factor {w : ℝ} (hw : 0 ≤ w) : w ≤ Real.exp (z^2) * w :=
  le_mul_of_one_le_left hw (Real.one_le_exp (sq_nonneg _))

theorem left_mass : G a ≤ 16*h^2 :=
  (remove_factor (z := z) (G_pos _)).trans (r.left_tail (by linarith [r.left,abs_nonneg z]))

theorem right_mass : Q b ≤ 16*h^2 :=
  (remove_factor (z := z) (Q_pos _)).trans (r.right_tail (by linarith [r.right,abs_nonneg z]))

theorem single :
    |(∫ x in a..b, φ x ^ 2) - Real.sqrt Real.pi| ≤ 32*h^2 := by
  have hi : Integrable (fun x => φ x ^ 2) := by
    simp_rw [square]
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have ht := truncate (C := 1) hi (a := a) (b := b) (fun x => ⟨sq_nonneg _,by
    rw [one_mul,sq]; exact mul_le_of_le_one_left (Gaussian.pos x).le (le_one _)⟩)
  rw [integral_sq] at ht
  rw [abs_sub_comm,abs_of_nonneg ht.1]
  linarith only [ht.2,r.left_mass,r.right_mass]

end Cut


def pairMass (z a b : ℝ) :=
  ∫ x in a..b, φ (x-z) * ∫ y in a..x, φ (y+z)

theorem pair_formula (z a b : ℝ) :
    pairMass z a b = (∫ t in a-z..b-z, integrand z t) -
      (∫ t in a-z..b-z, φ t) * G (a+z) := by
  unfold pairMass
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub
    ((integrand_cont z).intervalIntegrable _ _) ((cont.intervalIntegrable _ _).mul_const _),
    ← intervalIntegral.integral_comp_sub_right]
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [integrand]
  rw [intervalIntegral.integral_comp_add_right,← G_sub,mul_sub,
    show x-z+2*z = x+z by ring]

theorem Cut.pair (r : Cut h z a b) :
    0 ≤ ordered z - pairMass z a b ∧
    Real.exp (z^2) * (ordered z - pairMass z a b) ≤ 48*N*h^2 := by
  have hh := sub_le_sub_right r.ab z
  have hi := truncate (a := a-z) (b := b-z) (integrand_int z) (integrand_range z)
  have hn := N_pos
  have hp : 0 ≤ ∫ t in a-z..b-z, φ t :=
    intervalIntegral.integral_nonneg hh (fun t _ => (Gaussian.pos t).le)
  have hq : (∫ t in a-z..b-z, φ t) ≤ N := by
    rw [← G_sub]
    exact (sub_le_self _ (G_pos _)).trans (G_le _)
  have hL := r.left_tail (x := a-z) (by linarith [r.left,neg_le_abs z])
  have hR := r.right_tail (x := b-z) (by linarith [r.right,le_abs_self z])
  have hT := r.left_tail (x := a+z) (by linarith [r.left,le_abs_self z])
  rw [pair_formula,ordered,sub_sub_eq_add_sub,add_sub_right_comm]
  refine ⟨add_nonneg hi.1 (mul_nonneg hp (G_pos _)),?_⟩
  apply (mul_le_mul_of_nonneg_left
    (add_le_add hi.2 (mul_le_mul_of_nonneg_right hq (G_pos _))) (Real.exp_pos _).le).trans
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add hL hR) hT) hn.le]

theorem Cut.reflected (r : Cut h z a b) : Cut h z (-b) (-a) :=
  ⟨r.pos,r.small,r.window,neg_le_neg r.right,by linarith [r.left]⟩

theorem Cut.normal_mass (r : Cut h z a b) :
    |(∫ t in a+z..b+z, φ t) - N| ≤ 32*h^2 := by
  have hL := (Cut.remove_factor (z := z) (G_pos _)).trans
    (r.left_tail (x := a+z) (by linarith [r.left,le_abs_self z]))
  have hR := (Cut.remove_factor (z := z) (Q_pos _)).trans
    (r.right_tail (x := b+z) (by linarith [r.right,neg_le_abs z]))
  rw [← G_sub]
  exact abs_le.mpr ⟨by linarith [total (b+z)],by linarith [G_le (b+z),G_pos (a+z)]⟩

end Gaussian
end ReturnLaws
