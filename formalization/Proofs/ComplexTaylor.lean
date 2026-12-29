module

public import Statement
public import Proofs.ComplexBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Remainders of the complex amplitude and the integrated phase -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b x y M : ℝ} {S : Set ℝ}

theorem abs_mem_segment (h : y ∈ uIcc 0 x) : |y| ≤ |x| := by
  rcases mem_uIcc.mp h with h|h
  · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2)]
    exact neg_le_neg h.1

theorem derive_power_bound {f f' : ℝ → E} {j : ℕ} (hM : 0 ≤ M)
    (h₀ : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, ‖f' t‖ ≤ M*|t|^j) :
    ‖f x - f 0‖ ≤ M*|x|^(j+1) := by
  have hu := uIcc_subset_Icc h₀ hx
  have h := (convex_Icc (𝕜 := ℝ) (min 0 x) (max 0 x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := f') (fun t ht => (hd t (hu ht)).mono hu)
    (fun t ht => (hb t (hu ht)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_mem_segment ht) j) hM))
    left_mem_uIcc right_mem_uIcc
  simpa only [sub_zero,Real.norm_eq_abs,pow_succ,mul_assoc] using h

open Complex
variable {f f' f'' : ℝ → ℂ}

theorem complex_var (t : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun x : ℝ => (x : ℂ)) 1 S t := by
  simpa using ((hasDerivAt_id' t).ofReal_comp.hasDerivWithinAt (s := S))

theorem complex_linear_error (hM : 0 ≤ M) (h₀ : (0 : ℝ) ∈ Icc a b)
    (hx : x ∈ Icc a b) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, ‖f' t - f' 0‖ ≤ M*|t|) :
    ‖f x - f 0 - f' 0 * x‖ ≤ M*|x|^2 := by
  have h := derive_power_bound (f := fun t => f t - f 0 - f' 0 * t)
    (f' := fun t => f' t - f' 0) (j := 1) hM h₀ hx (fun t ht => by
      simpa only [mul_one] using ((hd t ht).sub_const (f 0)).fun_sub
        ((complex_var t _).const_mul (f' 0))) (fun t ht => by simpa using hb t ht)
  simpa using h

theorem complex_quadratic_error (hM : 0 ≤ M) (h₀ : (0 : ℝ) ∈ Icc a b)
    (hx : x ∈ Icc a b) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (z : ℂ) (hb : ∀ t ∈ Icc a b, ‖f' t - f' 0 - z*t‖ ≤ M*|t|^2) :
    ‖f x - f 0 - f' 0 * x - z * (x:ℂ)^2/2‖ ≤ M*|x|^3 := by
  have h := derive_power_bound (f := fun t => f t - f 0 - f' 0 * t - z * (t:ℂ)^2/2)
    (f' := fun t => f' t - f' 0 - z*t) hM h₀ hx (fun t ht => by
      have he := complex_var t (Icc a b)
      convert (((hd t ht).sub_const (f 0)).fun_sub (he.const_mul (f' 0))).fun_sub
        (((he.fun_pow 2).const_mul z).div_const 2) using 1
      norm_num
      ring) hb
  simpa using h


theorem CBound.lip_j (hf : CBound 4 a b M f) (hM : 0 ≤ M) (hab : a < b)
    (h₀ : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b) {j : ℕ} (hj : j < 4) :
    ‖iteratedDerivWithin j f (Icc a b) x -
      iteratedDerivWithin j f (Icc a b) 0‖ ≤ M*|x| := by
  simpa only [zero_add,pow_one] using
    derive_power_bound (j := 0) hM h₀ hx (fun t ht => hf.dj hab hj ht)
      (fun t ht => by simpa using hf.2 (j+1) hj t ht)

theorem CBound.linear_j (hf : CBound 4 a b M f) (hM : 0 ≤ M) (hab : a < b)
    (h₀ : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b) {j : ℕ} (hj : j < 3) :
    ‖iteratedDerivWithin j f (Icc a b) x - iteratedDerivWithin j f (Icc a b) 0 -
      iteratedDerivWithin (j+1) f (Icc a b) 0 * x‖ ≤ M*|x|^2 :=
  complex_linear_error hM h₀ hx (fun t ht => hf.dj hab (j := j) (by omega) ht)
    (fun t ht => hf.lip_j hM hab h₀ ht (by omega))

theorem CBound.expansion (hf : CBound 4 a b M f) (hM : 0 ≤ M) (ha : a < 0)
    (hb : 0 < b) (hx : x ∈ Icc a b) :
    ‖f x - f 0 - _root_.deriv f 0 * x‖ ≤ M*|x|^2 ∧
    ‖f x - f 0 - _root_.deriv f 0 * x - iteratedDeriv 2 f 0 * (x:ℂ)^2/2‖ ≤ M*|x|^3 := by
  have hab := ha.trans hb
  have h₀ : (0:ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hd := (hf.d1 h₀).hasDerivAt (Icc_mem_nhds ha hb)
  rw [hd.deriv,← hf.at_zero ha hb (by decide : 2 ≤ 4)]
  exact ⟨by simpa only [Nat.zero_add,iteratedDerivWithin_zero,iteratedDerivWithin_one] using
    hf.linear_j hM hab h₀ hx (by decide : 0 < 3),
    complex_quadratic_error hM h₀ hx (fun t ht => hf.d1 ht) _ (fun t ht => by
      simpa only [iteratedDerivWithin_one] using hf.linear_j hM hab h₀ ht (by decide : 1 < 3))⟩

theorem CBound.integral_expansion (hf : CBound 4 a b M f) (hM : 0 ≤ M)
    (ha : a < 0) (hb : 0 < b) (hx : x ∈ Icc a b) :
    let R := (∫ t in (0:ℝ)..x, f t) - f 0 * x - _root_.deriv f 0 * (x:ℂ)^2/2
    ‖R‖ ≤ M*|x|^3 ∧ ‖R - iteratedDeriv 2 f 0 * (x:ℂ)^3/6‖ ≤ M*|x|^4 := by
  let F := fun x : ℝ => (∫ t in (0:ℝ)..x, f t) - f 0 * x - _root_.deriv f 0 * (x:ℂ)^2/2
  let G := fun x => f x - f 0 - _root_.deriv f 0 * x
  have h₀ : (0:ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hd (t) (ht : t ∈ Icc a b) : HasDerivWithinAt F (G t) (Icc a b) t := by
    have he := complex_var t (Icc a b)
    convert ((Volterra.primitive hf.1.continuousOn h₀ ht).fun_sub
      (he.const_mul (f 0))).fun_sub (((he.fun_pow 2).const_mul (_root_.deriv f 0)).div_const 2) using 1
    unfold G
    norm_num
    ring
  have h₁ := derive_power_bound hM h₀ hx hd (fun t ht => (hf.expansion hM ha hb ht).1)
  let z := iteratedDeriv 2 f 0
  have h₂ := derive_power_bound (f := fun t => F t - z*(t:ℂ)^3/6)
    (f' := fun t => G t - z*(t:ℂ)^2/2) hM h₀ hx (fun t ht => by
      convert (hd t ht).fun_sub ((((complex_var t _).fun_pow 3).const_mul z).div_const 6) using 1
      norm_num
      ring) (fun t ht => (hf.expansion hM ha hb ht).2)
  simpa [F,z] using And.intro h₁ h₂

end ReturnLaws

