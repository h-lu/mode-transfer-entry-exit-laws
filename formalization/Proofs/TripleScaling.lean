module

public import Statement
public import Proofs.GaussianCut

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact rescaling of the direct and middle paths -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian

def scaled (e x : ℝ) := (x+1)/Real.sqrt e

theorem scaled_cut (hv : b 0 < v) (hd : |d| ≤ 1/4) (he : 0 < e) (hs : Real.sqrt e ≤ 1/2) :
    Cut (Real.sqrt e) (z e d) (scaled e (-2)) (scaled e v) := by
  have hh := Real.sqrt_pos.mpr he
  refine ⟨hh,hs,?_,?_,?_⟩
  · rw [z,abs_div,abs_of_pos hh,div_right_comm]
    exact div_le_div_of_nonneg_right hd hh.le
  · unfold scaled
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by norm_num) hh.le
  · have := terminal_lt hv
    unfold u at this
    exact div_le_div_of_nonneg_right (by linarith) hh.le

theorem rescale (he : 0 < e) (f : ℝ → ℝ) (s t : ℝ) :
    (∫ x in s..t, f (scaled e x)) = Real.sqrt e * ∫ y in scaled e s..scaled e t, f y := by
  unfold scaled
  rw [intervalIntegral.integral_comp_add_right (fun x => f (x/Real.sqrt e)) 1,
    intervalIntegral.integral_comp_div f (Real.sqrt_pos.mpr he).ne',smul_eq_mul]

theorem weight₂₀ (he : 0 < e) (d x : ℝ) :
    weight e d 2 0 x = φ (scaled e x)^2 := by
  rw [weight,F₀,F₂,Gaussian.square,scaled,div_pow,Real.sq_sqrt he.le]
  congr 1
  ring

def scaleFactor (z : ℝ) := Real.exp (z^2/2)

theorem weight₁₀ (he : 0 < e) (d x : ℝ) :
    weight e d 1 0 x = scaleFactor (z e d) * φ (scaled e x + z e d) := by
  rw [weight,F₀,F₁,scaleFactor,φ,← Real.exp_add,scaled,z,← add_div (x+1) d,div_pow,div_pow,
    Real.sq_sqrt he.le]
  congr 1
  ring

theorem weight₂₁ (he : 0 < e) (d x : ℝ) :
    weight e d 2 1 x = scaleFactor (z e d) * φ (scaled e x - z e d) := by
  rw [weight,F₁,F₂,scaleFactor,φ,← Real.exp_add,scaled,z,← sub_div,div_pow,div_pow,
    Real.sq_sqrt he.le]
  congr 1
  ring

theorem weight_rev (e d : ℝ) (i j : Fin 3) (x : ℝ) :
    weight e d i j x = (weight e d j i x)⁻¹ := by
  rw [weight,weight,← Real.exp_neg,← neg_div,neg_sub]

theorem one_direct (he : 0 < e) (d t : ℝ) :
    one e d 2 t = Real.sqrt e * ∫ x in scaled e (-2)..scaled e t, φ x ^ 2 := by
  simp only [one,step,mul_one,weight₂₀ he]
  exact rescale he (fun x => φ x ^ 2) _ _

theorem one_in (he : 0 < e) (d t : ℝ) :
    one e d 1 t = scaleFactor (z e d) *
      (Real.sqrt e * ∫ x in scaled e (-2)..scaled e t, φ (x + z e d)) := by
  simp only [one,step,mul_one,weight₁₀ he]
  rw [intervalIntegral.integral_const_mul,rescale he (fun x => φ (x+z e d))]


theorem two_middle (he : 0 < e) (d t : ℝ) :
    two e d 1 2 t = e * Real.exp (z e d^2) *
      pairMass (z e d) (scaled e (-2)) (scaled e t) := by
  let z₀ := z e d
  let F := fun x => φ (x-z₀) * ∫ y in scaled e (-2)..x, φ (y+z₀)
  let C := scaleFactor z₀ * scaleFactor z₀ * Real.sqrt e
  have heq (x : ℝ) : weight e d 2 1 x * one e d 1 x = C * F (scaled e x) := by
    rw [weight₂₁ he,one_in he]
    unfold C F z₀
    ring
  have hC : C * Real.sqrt e = e * Real.exp (z e d ^ 2) := by
    unfold C z₀ scaleFactor
    rw [← Real.exp_add,add_halves,mul_assoc,Real.mul_self_sqrt he.le,mul_comm]
  rw [two,step]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,rescale he F,← mul_assoc,hC]
  rfl

theorem barrier_scale (he : 0 < e) (d : ℝ) :
    barrier e d * Real.exp (z e d^2) = Real.exp ((max (-d) 0)^2/e) := by
  rw [barrier,z,div_pow,Real.sq_sqrt he.le,← Real.exp_add,← add_div]
  rcases le_total 0 d with hp|hp
  · simp [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
  · simp [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp)]

theorem barrier_le (he : 0 < e) (d : ℝ) : barrier e d ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) he.le)

theorem barrier_pos (e d : ℝ) : 0 < barrier e d := Real.exp_pos _

theorem direct_error (hv : b 0 < v) (hd : |d| ≤ 1/4) (he : 0 < e)
    (hs : Real.sqrt e ≤ 1/2) :
    |barrier e d * one e d 2 v - barrier e d * (Real.sqrt e * Real.sqrt Real.pi)| ≤
      32 * Real.sqrt e ^ 3 := by
  have hh := Real.sqrt_pos.mpr he
  have hk := (scaled_cut hv hd he hs).single
  rw [one_direct he,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos hh,
    abs_of_pos (barrier_pos _ _)]
  apply (mul_le_of_le_one_left (by positivity) (barrier_le he d)).trans
  apply (mul_le_mul_of_nonneg_left hk hh.le).trans
  exact le_of_eq (by ring)

theorem middle_error (hv : b 0 < v) (hd : |d| ≤ 1/4) (he : 0 < e)
    (hs : Real.sqrt e ≤ 1/2) :
    |barrier e d * two e d 1 2 v - Real.exp ((max (-d) 0)^2/e) * (e * ordered (z e d))| ≤
      48 * N * Real.sqrt e ^ 4 := by
  obtain ⟨h₁,h₂⟩ := (scaled_cut hv hd he hs).pair
  rw [two_middle he,← barrier_scale he,abs_sub_comm,
    show ∀ a b c d f : ℝ, a*b*(c*d)-a*(c*b*f) = a*(c*(b*(d-f))) by intros; ring,
    abs_of_nonneg (mul_nonneg (barrier_pos _ _).le
      (mul_nonneg he.le (mul_nonneg (Real.exp_pos _).le h₁)))]
  apply (mul_le_of_le_one_left (mul_nonneg he.le
    (mul_nonneg (Real.exp_pos _).le h₁)) (barrier_le he d)).trans
  apply (mul_le_mul_of_nonneg_left h₂ he.le).trans
  rw [show (4:ℕ) = 2+2 by decide,pow_add,Real.sq_sqrt he.le]
  exact le_of_eq (by ring)

end Triple
end ReturnLaws
