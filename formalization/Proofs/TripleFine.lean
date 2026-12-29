module

public import Statement
public import Proofs.TripleWindow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Signed addition at the sharper three-jump precision -/

def Estimate (s C x y : ℝ) := |x-y| ≤ C*s

namespace Estimate
variable {s C D x y z a b : ℝ}

theorem add (h : Estimate s C x y) (h' : Estimate s D a b) :
    Estimate s (C+D) (x+a) (y+b) := by
  rw [Estimate,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h h')

theorem mul (h : Estimate s C x y) (m : ℝ) :
    Estimate s (|m| * C) (m*x) (m*y) := by
  rw [Estimate,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem trans (h : Estimate s C x y) (h' : Estimate s D y z) :
    Estimate s (C+D) x z := by
  rw [Estimate,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h h')

theorem convert_scale (h : Estimate s C x y) (hc : 0 ≤ C) (hs : s ≤ a) :
    Estimate a C x y := le_trans h (mul_le_mul_of_nonneg_left hs hc)

theorem bound (h : Estimate s C x y) : |x-y| ≤ C*s := h

end Estimate

namespace Gaussian

theorem ordered_mills {z : ℝ} (hz : 0 < z) :
    |ordered z - (2*Real.pi - Real.sqrt Real.pi*Real.exp (-z^2)/z)| ≤
      Real.sqrt Real.pi*Real.exp (-z^2)/z^3 := by
  let x := Real.sqrt 2 * z
  have hx : 0 < x := mul_pos (by positivity) hz
  have hmain : N * (φ x/x) = Real.sqrt Real.pi * Real.exp (-z^2)/z := by
    rw [N_eq]
    unfold x
    rw [scaled]
    field_simp
  have he : ordered z - (2*Real.pi - Real.sqrt Real.pi*Real.exp (-z^2)/z) =
      -(N * (Q x - φ x/x)) := by
    rw [ordered_eq,← hmain,← N_sq]
    change N * G x - _ = _
    linarith only [congrArg (N * ·) (total x)]
  rw [he,abs_neg,abs_mul,abs_of_pos N_pos]
  apply (mul_le_mul_of_nonneg_left (mills hx).2 N_pos.le).trans
  unfold x
  rw [scaled,N_eq,mul_pow]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end Gaussian

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian
variable {Q : ℝ}

def precision (e d : ℝ) := Real.sqrt e ^ 3 / z e d ^ 3

namespace Window
variable (w : Window Q e d)
include w

theorem extra_small : Real.sqrt e ^ 4 * logScale e ^ 2 ≤ precision e d := by
  rw [precision,le_div_iff₀ (pow_pos w.zpos 3)]
  linarith only [mul_le_mul_of_nonneg_left w.cubed (by positivity : 0 ≤ Real.sqrt e ^ 3)]

theorem extra : Real.sqrt e ^ 4 ≤ precision e d :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w.log)).trans w.extra_small

theorem direct (hv : b 0 < v) :
    Estimate (precision e d) (32 * Real.exp Q) (barrier e d * one e d 2 v)
      (barrier e d * (Real.sqrt e * Real.sqrt Real.pi)) := by
  have h := (w.domain hv).single
  refine Estimate.convert_scale (s := Real.sqrt e ^ 4) ?_ (by positivity) w.extra
  rw [Estimate,one_direct w.pos,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos w.root,
    abs_of_pos (barrier_pos _ _)]
  apply (mul_le_mul w.barrier_bound (mul_le_mul_of_nonneg_left h w.root.le)
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem middle (hv : b 0 < v) :
    Estimate (precision e d) (48*N + Real.sqrt Real.pi*Real.exp Q)
      (barrier e d * two e d 1 2 v)
      (e * (2*Real.pi - Real.sqrt Real.pi * barrier e d / z e d)) := by
  have hn := N_pos
  have h := middle_error hv w.dabs w.pos w.cut
  rw [max_eq_right (neg_nonpos.mpr w.dpos.le),zero_pow (by decide : 2 ≠ 0),
    zero_div,Real.exp_zero,one_mul] at h
  apply Estimate.trans (Estimate.convert_scale h (by positivity) w.extra)
  rw [Estimate,← mul_sub,abs_mul,abs_of_pos w.pos,w.barrier_z]
  apply (mul_le_mul_of_nonneg_left (ordered_mills w.zpos) w.pos.le).trans
  rw [← w.barrier_z,precision,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg w.zpos.le _)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w.barrier_bound (Real.sqrt_nonneg _)) w.pos.le).trans
  linear_combination -Real.sqrt Real.pi * Real.sqrt e * Real.exp Q * Real.sq_sqrt w.pos.le

theorem bypass_fine (hv : b 0 < v) (hv' : v ≤ 0.64) :
    Estimate (precision e d) (Real.exp Q * bypassK)
      (barrier e d * three e d 2 0 v) 0 := by
  have hk := bypassK_pos
  refine Estimate.convert_scale ?_ (by positivity) w.extra_small
  rw [Estimate,sub_zero,abs_mul,abs_of_pos (barrier_pos _ _)]
  apply (mul_le_mul w.barrier_bound (w.bypass hv hv') (abs_nonneg _) (by positivity)).trans
  have h := mul_le_mul_of_nonneg_left (show logScale e ≤ logScale e ^ 2 by nlinarith [w.log])
    (show 0 ≤ Real.exp Q * bypassK * Real.sqrt e ^ 4 by positivity)
  linarith only [h]

theorem loop_one (hv : b 0 < v) :
    Estimate (precision e d) triangleK (barrier e d * three e d 1 0 v)
      (Real.sqrt e ^ 3 * (Real.pi / z e d)) := by
  exact (w.first_loop hv).trans_eq (by unfold precision; ring)

theorem loop_two (hv : b 0 < v) (hv' : v ≤ 0.64) :
    Estimate (precision e d) triangleK (barrier e d * three e d 2 1 v)
      (Real.sqrt e ^ 3 * (Real.pi / z e d)) := by
  exact (w.last_loop hv hv').trans_eq (by unfold precision; ring)

end Window

def loopCoefficient (B : Op 3) :=
  Real.pi * mat B 2 0 * (mat B 1 0 * mat B 0 1 + mat B 2 1 * mat B 1 2)

def thirdK (B : Op 3) (Q : ℝ) :=
  |mat B 2 0 * (mat B 0 1 * mat B 1 0)| * triangleK +
  |mat B 2 0 * (mat B 0 2 * mat B 2 0)| * (Real.exp Q * bypassK) +
  |mat B 2 1 * (mat B 1 2 * mat B 2 0)| * triangleK

def pairK (B : Op 3) (Q : ℝ) :=
  |mat B 2 0| * (32 * Real.exp Q) + |P B| * (48*N + Real.sqrt Real.pi*Real.exp Q)

theorem thirdK_nonneg (B : Op 3) (Q : ℝ) : 0 ≤ thirdK B Q := by
  have := triangleK_pos
  have := bypassK_pos
  unfold thirdK
  positivity

theorem pairK_nonneg (B : Op 3) (Q : ℝ) : 0 ≤ pairK B Q := by
  have := N_pos
  unfold pairK
  positivity

theorem Window.third_term (w : Window Q e d) (hB : Coupled B) (hv : b 0 < v)
    (hv' : v ≤ 0.64) :
    Estimate (precision e d) (thirdK B Q) (barrier e d * path B e d 3 2 v)
      (Real.sqrt e ^ 3 * loopCoefficient B / z e d) := by
  have h₁ := (w.loop_one hv).mul (mat B 2 0 * (mat B 0 1 * mat B 1 0))
  have h₂ := (w.bypass_fine hv hv').mul (mat B 2 0 * (mat B 0 2 * mat B 2 0))
  have h₃ := (w.loop_two hv hv').mul (mat B 2 1 * (mat B 1 2 * mat B 2 0))
  rw [path_three hB,loopCoefficient,thirdK]
  convert (h₁.add h₂).add h₃ using 1 <;> ring

theorem Window.pair_term (w : Window Q e d) (hB : Coupled B) (hv : b 0 < v)
    (hv' : v ≤ 0.64) :
    Estimate (precision e d) (pairK B Q) (partialD B v e d 2)
      (e * main B (q e d) - Real.sqrt e ^ 3 * Real.sqrt Real.pi * P B *
        Real.exp (-q e d) / z e d) := by
  rw [first_two hB hv hv' w.dabs,pairK]
  convert ((w.direct hv).mul (mat B 2 0)).add ((w.middle hv).mul (P B)) using 1
  rw [main,w.barrier_q]
  conv => lhs; lhs; lhs; rw [← Real.sq_sqrt w.pos.le]
  conv => rhs; rhs; rhs; lhs; rw [← Real.sq_sqrt w.pos.le]
  ring

theorem Window.partial_fine (w : Window Q e d) (hB : Coupled B) (hv : b 0 < v)
    (hv' : v ≤ 0.64) :
    Estimate (precision e d) (pairK B Q + thirdK B Q) (partialD B v e d 3)
      (e * fine B e d) := by
  rw [third hB hv hv' w.dabs]
  convert (w.pair_term hB hv hv').add (w.third_term hB hv hv') using 1
  rw [fine,G,main,loopCoefficient]
  rw [show Real.sqrt e ^ 3 = e * Real.sqrt e by rw [pow_succ,Real.sq_sqrt w.pos.le]]
  ring

theorem Window.after_three (w : Window Q e d) {C : ℝ} (hC : 0 < C)
    (hv : b 0 < v) (h : (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True) :
    Estimate (precision e d) (2*C^5) (D B v e d) (partialD B v e d 3) := by
  refine Estimate.convert_scale ?_ (by positivity) w.extra_small
  rw [Estimate,← mul_assoc]
  exact fine_tail hv h

theorem fine_expansion (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (Q : ℝ) :
    ∃ C > 0, Small fun e => ∀ d ∈ Ioc (0 : ℝ) (1/4), |q e d| ≤ Q →
      |D B v e d/e - fine B e d| ≤ C * Real.sqrt e / (z e d)^3 := by
  obtain ⟨K,hK,hs⟩ := series_bounds B hv hv'
  let C := 2*K^5 + (pairK B Q + thirdK B Q)
  have hp := pairK_nonneg B Q
  have ht := thirdK_nonneg B Q
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hs,window Q] with e he hw d hd hq
  have w := hw d hd hq
  have h := (w.after_three hK hv (he d w.dabs).2).trans (w.partial_fine hB hv hv')
  rw [div_sub' w.pos.ne',abs_div,abs_of_pos w.pos,div_le_iff₀ w.pos]
  apply h.bound.trans_eq
  change C * precision e d = _
  rw [precision,pow_succ,Real.sq_sqrt w.pos.le]
  ring

end Triple
end ReturnLaws
