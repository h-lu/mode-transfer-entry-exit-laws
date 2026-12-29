module

public import Statement
public import Proofs.GaussianProduct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The finite ordered triple integral -/

namespace Gaussian
variable {a b c x y z h : ℝ}

def triangleMass (z a b : ℝ) :=
  ∫ t in a..b, φ t ^ 2 * ∫ y in a..t, (φ (y+z))⁻¹ * ∫ s in a..y, φ (s+z)

theorem pair_translate (z a b : ℝ) :
    (∫ x in a+z..b+z, paired (a+z) z x) = pairMass z a b := by
  rw [← intervalIntegral.integral_comp_add_right _ z,pairMass]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [paired]
  rw [segment_int,intervalIntegral.integral_comp_add_right φ z,
    show x+z-2*z = x-z by ring]

theorem triangle_translate (z a b : ℝ) :
    (∫ x in a+z..b+z, excursion (a+z) z x) = Real.exp (-z^2) * triangleMass z a b := by
  rw [← intervalIntegral.integral_comp_add_right _ z,triangleMass,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have he : φ (t+z-2*z) * φ (t+z) = Real.exp (-z^2) * φ t ^ 2 := by
    rw [square,φ,φ,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  dsimp only [excursion]
  rw [back,← mul_assoc,he,mul_assoc (Real.exp _),
    ← intervalIntegral.integral_comp_add_right (ratio (a+z)) z]
  congr 2
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [ratio]
  rw [segment_int,intervalIntegral.integral_comp_add_right φ z,div_eq_mul_inv,mul_comm]

theorem Cut.zh (r : Cut h z a b) : z*h ≤ 1 := by
  have ht : z ≤ 1/h := by linarith [r.window,r.large,le_abs_self z]
  exact (le_div_iff₀ r.pos).mp ht

theorem Cut.pair_scaled_error (r : Cut h z a b) (hz : 1 ≤ z) :
    (2*z)^2 * |pairMass z a b - N^2| ≤ 4 * (48*N+N) := by
  have hz' : 0 < z := one_pos.trans_le hz
  have hn := N_pos
  have he : z^2 * (ordered z - pairMass z a b) ≤ 48*N := by
    have hh := (Cut.remove_factor (z := z) r.pair.1).trans r.pair.2
    have hh₁ := pow_le_pow_left₀ (mul_nonneg hz'.le r.pos.le) r.zh 2
    rw [mul_pow,one_pow] at hh₁
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg z),
      mul_le_mul_of_nonneg_left hh₁ hn.le]
  let t := Real.sqrt 2*z
  have hq : Q t ≤ φ t := Q_le (one_le_mul_of_one_le_of_one_le
    (by norm_num [Real.le_sqrt] : (1:ℝ) ≤ Real.sqrt 2) hz)
  have hm := exp_square t
  have ht : t^2 = 2*z^2 := by rw [show t = _ from rfl,mul_pow,Real.sq_sqrt (by norm_num)]
  rw [ht] at hm
  have hQ : z^2 * Q t ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg z),hm]
  have hi : N^2 - ordered z = N * Q t := by
    rw [ordered_eq]
    change N^2 - N * G t = _
    linarith only [congrArg (N * ·) (total t)]
  rw [abs_sub_comm,abs_of_nonneg (by linarith only [hi,mul_nonneg hn.le (Q_pos t),r.pair.1] :
    0 ≤ N^2 - pairMass z a b)]
  linarith only [he,mul_le_mul_of_nonneg_left hQ hn.le,congrArg (z^2 * ·) hi]

def triangleK := 4*(48*N+N) + errorK*(4*N) + (4*majorK*33^3 + 4*N)
theorem triangleK_pos : 0 < triangleK := by
  have := N_pos
  have := errorK_pos
  have := majorK_pos
  unfold triangleK
  positivity

theorem Cut.triple (r : Cut h z a b) (hr : Separated (a+z) z) :
    |Real.exp (-z^2) * triangleMass z a b - Real.pi / z| ≤ triangleK / z^3 := by
  have hz := hr.zpos
  let R := ∫ x in a+z..b+z, defect (a+z) z x
  let E := corrector (a+z) z (b+z)
  have hE : 2*z*|E| ≤ 4*majorK*33^3 + 4*N :=
    hr.endpoint_bound (by linarith [r.window,r.right,le_abs_self z])
  have hR : 2*z*|R| ≤ errorK*(4*N) := hr.integrated_error (add_le_add_left r.ab _)
  have h := integrated_corrector (a+z) (b+z) z
  rw [pair_translate,triangle_translate] at h
  have hid : (2*z)^3 * (Real.exp (-z^2) * triangleMass z a b - Real.pi / z) =
      (2*z)^2*(pairMass z a b - N^2) + 2*z*R - 2*z*E := by
    unfold R E
    rw [h,N_sq]
    field_simp
    ring
  have hb : |(2*z)^3 * (Real.exp (-z^2)*triangleMass z a b - Real.pi/z)| ≤ triangleK := by
    rw [hid]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul,abs_mul (2*z) R,abs_mul (2*z) E,abs_of_pos (by positivity : 0 < 2*z),
      abs_of_pos (by positivity : 0 < (2*z)^2)]
    exact add_le_add (add_le_add (r.pair_scaled_error hr.center) hR) hE
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2*z)^3)] at hb
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le (by linarith : z ≤ 2*z) 3)
    (abs_nonneg _)).trans hb

end Gaussian
end ReturnLaws
