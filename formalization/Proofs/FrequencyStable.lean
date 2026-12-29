module

public import Statement
public import Proofs.FrequencyRay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A stable equation on the entrance segment -/

/-- A forcing bound in the presence of a strictly dissipative diagonal. -/
theorem dissipative_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {a b e A : ℝ} (he : 0 < e) (hA : 0 ≤ A) (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ q p : E, HasDerivWithinAt u (q + p) (Icc a b) t ∧
      e * ⟪u t,q⟫ ≤ -‖u t‖^2 ∧ ‖p‖ ≤ A) :
    ‖u b‖ ≤ Real.exp (-(b-a)/2/e)*‖u a‖ + e*A := by
  have h := exp_compare (f := fun t => ‖u t‖^2 - (e*A)^2) (g := fun t => -t/e) hab
    (fun t ht => by
      obtain ⟨q,p,hp,hq,ha⟩ := hd t ht
      refine ⟨_,_,hp.norm_sq.sub_const _,((hasDerivAt_id' t).neg.div_const e).hasDerivWithinAt,?_⟩
      rw [inner_add_right]
      have hi := (real_inner_le_norm (u t) p).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      linarith only [hq,mul_le_mul_of_nonneg_left hi he.le,sq_nonneg (‖u t‖-e*A)])
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,show Real.exp (-(b-a)/2/e)^2 = Real.exp (-b/e - -a/e) by
    rw [sq,← Real.exp_add]; congr 1; ring]
  linarith only [h,mul_nonneg (sq_nonneg (e*A)) (Real.exp_pos (-b/e - -a/e)).le,
    (by positivity : 0 ≤ 2*(Real.exp (-(b-a)/2/e)*‖u a‖)*(e*A))]

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {Y : ℂ → Planes} {w : ℂ} {L : ℝ}
local notation "J" => Icc (0:ℝ) 1
variable {u v f g d : ℝ → ℂ} {A : ℝ}

theorem stable_complex (he : 0 < e) (hx : x ∈ J) (hA : 0 ≤ A)
    (hs : ∀ t ∈ J, (d t).re ≤ -1)
    (hd : ∀ t ∈ J, ∃ p, HasDerivAt v (d t/e * v t + p) t ∧ ‖p‖ ≤ A) :
    ‖v x‖ ≤ Real.exp (-x/2/e)*‖v 0‖ + e*A := by
  have h := dissipative_bound (u := v) he hA hx.1 (fun t ht => by
    have hh := Icc_subset_Icc_right hx.2 ht
    obtain ⟨p,hp,hb⟩ := hd t hh
    refine ⟨_,_,hp.hasDerivWithinAt,?_,hb⟩
    rw [diag_re,div_ofReal_re,← mul_assoc,mul_div_cancel₀ _ he.ne']
    linarith only [mul_le_mul_of_nonneg_right (hs t hh) (sq_nonneg ‖v t‖)])
  simpa using h

structure Stable (e L : ℝ) (d f g u v : ℝ → ℂ) : Prop extends SaddleRegime e L where
  first : Coefficient L f
  second : Coefficient L g
  rate : ∀ t ∈ J, (d t).re ≤ -1 ∧ ∃ p, HasDerivAt d p t ∧ ‖p‖ ≤ L
  left : u 0 = 1
  right : v 0 = 0
  du : ∀ t ∈ J, HasDerivAt u (f t * v t) t
  dv : ∀ t ∈ J, HasDerivAt v (d t/e * v t + g t * u t) t

namespace Stable
variable (h : Stable e L d f g u v)
include h

theorem power : 16 * L^2 * e ≤ 1 :=
  (mul_le_mul_of_nonneg_left h.le_root (by positivity : 0 ≤ 16*L^2)).trans h.front

theorem forced (ha : ∀ t ∈ J, ‖u t‖ ≤ A) (hx : x ∈ J) :
    ‖v x‖ ≤ e*(L*A) := by
  have hA := (norm_nonneg _).trans (ha x hx)
  have hh := stable_complex h.pos hx (mul_nonneg h.Lpos.le hA) (fun _ ht => (h.rate _ ht).1)
    (fun t ht => ⟨_,h.dv t ht,by
      rw [norm_mul]
      exact mul_le_mul (h.second t ht).1 (ha t ht) (norm_nonneg _) h.Lpos.le⟩)
  simpa only [h.right,norm_zero,mul_zero,zero_add] using hh

theorem deviation (ha : ∀ t ∈ J, ‖u t‖ ≤ A) (hx : x ∈ J) :
    ‖u x - 1‖ ≤ L^2*e*A := by
  have hA := (norm_nonneg _).trans (ha x hx)
  have he := h.pos
  have hh := norm_increment (f := u) (left_mem_Icc.mpr zero_le_one) hx hx.1
    (continuousOn_const (c := L^2*e*A)) (fun t ht =>
      ⟨_,(h.du t ht).hasDerivWithinAt,by
        rw [norm_mul]
        apply (mul_le_mul (h.first t ht).1 (h.forced ha ht) (norm_nonneg _) h.Lpos.le).trans
        exact le_of_eq (by ring)⟩)
  rw [h.left,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  exact hh.trans (mul_le_of_le_one_left (by positivity) hx.2)

theorem bounded (hx : x ∈ J) : ‖u x‖ ≤ 2 := by
  have hc : ContinuousOn u J := fun _ ht => (h.du _ ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.norm
  have h₁ := h.deviation (A := ‖u t‖) (fun _ ht' => hm ht') ht
  have h₂ := norm_le_norm_sub_add (u t) 1
  rw [norm_one] at h₂
  apply le_trans (show ‖u x‖ ≤ ‖u t‖ from hm hx)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.power (norm_nonneg (u t))]

theorem size_v (hx : x ∈ J) : ‖v x‖ ≤ 2*L*e :=
  (h.forced (fun _ ht => h.bounded ht) hx).trans_eq (by ring)

theorem size_u (hx : x ∈ J) : ‖u x - 1‖ ≤ 2*L^2*e :=
  (h.deviation (fun _ ht => h.bounded ht) hx).trans_eq (by ring)

theorem diagonal (hx : x ∈ J) : 1 ≤ ‖d x‖ := by
  linarith only [(h.rate x hx).1,neg_le_abs (d x).re,abs_re_le_norm (d x)]

theorem nonzero (hx : x ∈ J) : d x ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (h.diagonal hx))

theorem ratio_bound (hx : x ∈ J) : ‖g x / d x‖ ≤ L := by
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) (h.diagonal hx)).trans (h.second x hx).1

theorem ratio_deriv (hx : x ∈ J) : ∃ p,
    HasDerivAt (fun t => g t/d t) p x ∧ ‖p‖ ≤ L+L^2 := by
  obtain ⟨a,ha,ha'⟩ := (h.second x hx).2
  obtain ⟨b,hb,hb'⟩ := (h.rate x hx).2
  refine ⟨_,ha.fun_div hb (h.nonzero hx),?_⟩
  rw [sub_div,sq,mul_div_mul_right _ _ (h.nonzero hx)]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_div,norm_mul,norm_mul]
  refine add_le_add ((div_le_self (norm_nonneg _) (h.diagonal hx)).trans ha') ?_
  apply (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (h.diagonal hx) (h.diagonal hx))).trans
  rw [sq]
  exact mul_le_mul (h.second x hx).1 hb' (norm_nonneg _) h.Lpos.le

theorem corrected (hx : x ∈ J) :
    let R (t : ℝ) := v t + e*(g t/d t*u t)
    ∃ p, HasDerivAt R (d x/e*R x+p) x ∧ ‖p‖ ≤ e*(2*L+4*L^2) := by
  obtain ⟨p,hp,hp'⟩ := h.ratio_deriv hx
  have hh := (h.dv x hx).fun_add ((hp.fun_mul (h.du x hx)).const_mul (e:ℂ))
  have he := h.pos
  have hl := h.Lpos
  have hv : ‖v x‖ ≤ 2 := by
    have hm : L ≤ L^2 := by nlinarith [h.size]
    linarith only [h.size_v hx,h.power,mul_le_mul_of_nonneg_right hm he.le]
  refine ⟨(e:ℂ)*(p*u x + (g x / d x)*(f x*v x)),?_,?_⟩
  · convert hh using 1
    have hn : (e:ℂ) ≠ 0 := ofReal_ne_zero.mpr he.ne'
    have hnx := h.nonzero hx
    field_simp
  · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos he]
    apply mul_le_mul_of_nonneg_left _ he.le
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul hp' (h.bounded hx) (norm_nonneg _) (by positivity))
      (mul_le_mul (h.ratio_bound hx) (mul_le_mul (h.first x hx).1 hv (norm_nonneg _) hl.le)
        (by positivity) hl.le)).trans
    exact le_of_eq (by ring)

theorem correction :
    ‖v 1 + e*(g 1/d 1*u 1)‖ ≤ (3*L + 4*L^2)*e^2 := by
  have he := h.pos
  have hl := h.Lpos
  have h₀ : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have hh := stable_complex (v := fun t => v t + e*(g t/d t*u t)) he h₁
    (A := e*(2*L+4*L^2)) (by positivity) (fun _ ht => (h.rate _ ht).1)
    (fun _ ht => h.corrected ht)
  rw [h.left,h.right,zero_add,mul_one,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos he,
    show -(1:ℝ)/2 = -0.5 by norm_num] at hh
  have hi := mul_le_mul h.damp
    ((mul_le_of_le_one_left (norm_nonneg _) (h.le_root.trans h.small)).trans (h.ratio_bound h₀))
    (mul_nonneg he.le (norm_nonneg _)) (sq_nonneg e)
  linarith only [hh,hi]

end Stable
end Oscillator
end ReturnLaws
