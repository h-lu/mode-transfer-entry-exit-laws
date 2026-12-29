module

public import Statement
public import Proofs.TripleSecant
public import Proofs.TripleRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniqueness in any prescribed bounded window -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
variable {f l : ℝ}
variable {m Q : ℝ}

theorem tail_at_zero (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hd : |d| ≤ 1/4) (hz : D B v e d = 0) :
    rawTail B v e d = -(mat B 2 0 * one e d 2 v + P B * two e d 1 2 v) := by
  rw [rawTail,hz,first_two hB hv hv' hd,div_eq_iff (barrier_pos _ _).ne']
  ring

theorem tail_gap (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (he : 0 < e)
    (hd : Zero B v e l m d) (hf : Zero B v e l m f) :
    |rawTail B v e f - rawTail B v e d| =
      |P B| * |two e f 1 2 v - two e d 1 2 v| := by
  rw [tail_at_zero hB hv hv' (d_small hf.1) hf.2.2,
    tail_at_zero hB hv hv' (d_small hd.1) hd.2.2,one_direct he,one_direct he,
    neg_sub_neg,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_sub_comm]

theorem window_width {x l m : ℝ} (hx : x ∈ Icc l m) : |x| ≤ |l|+|m| := by
  exact abs_le.mpr ⟨by linarith [hx.1,neg_le_abs l,abs_nonneg m],
    by linarith [hx.2,le_abs_self m,abs_nonneg l]⟩

theorem zero_unique (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (hP : P B ≠ 0) (l m : ℝ) :
    Small fun e => ∀ d f, Zero B v e l m d → Zero B v e l m f → f = d := by
  let Q := |l|+|m|
  obtain ⟨K,_,ht⟩ := tail_uniform hB hv hv' Q
  have hp := abs_pos.mpr hP
  filter_upwards [ht,window Q,steep hv l (K/|P B|)] with e hr hw hs
  have excl (d f : ℝ) (hd : Zero B v e l m d) (hf : Zero B v e l m f) (hlt : d < f) :
      False := by
    have wd := hw _ hd.1 (window_width hd.2.1)
    have wf := hw _ hf.1 (window_width hf.2.1)
    have ht' := hr d f wd wf hlt.le
    rw [tail_gap hB hv hv' wd.pos hd hf] at ht'
    have hh := hs d f hd.1.1 hd.2.1.1 hlt
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp,mul_comm _ |P B|] at hh
    exact (hh.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)).not_ge ht'
  intro d f hd hf
  exact le_antisymm (le_of_not_gt (excl d f hd hf)) (le_of_not_gt (excl f d hf hd))


theorem exp_remainder (x : ℝ) :
    |x - (1 - Real.exp (-x))| ≤ Real.exp x * (1 - Real.exp (-x))^2 := by
  have hn := Real.add_one_le_exp (-x)
  have hp := Real.add_one_le_exp x
  have hi := Real.exp_pos x
  have he : Real.exp x * (1 - Real.exp (-x))^2 =
      Real.exp x + Real.exp (-x) - 2 := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [he,abs_of_nonneg (by linarith only [hn] : 0 ≤ x-(1-Real.exp (-x)))]
  linarith only [hp]

def leading (B : Op 3) := 2*Real.pi*P B

theorem leading_ne (h : mat B 2 0 * P B < 0) : leading B ≠ 0 :=
  mul_ne_zero (by positivity) (P_nonzero h)

def correctionK (B : Op 3) (Q : ℝ) :=
  |loopCoefficient B| + |Real.sqrt Real.pi * P B| * Real.exp Q

theorem correctionK_nonneg (B : Op 3) (Q : ℝ) : 0 ≤ correctionK B Q := by
  unfold correctionK
  positivity

theorem G_bound (B : Op 3) (hx : |x| ≤ Q) : |G B x| ≤ correctionK B Q := by
  rw [G,correctionK,loopCoefficient]
  apply (abs_sub _ _).trans
  rw [abs_mul _ (Real.exp _),abs_of_pos (Real.exp_pos _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans hx)) (abs_nonneg _))

theorem main_zero (h : mat B 2 0 * P B < 0) : main B (q₀ B) = 0 := by
  rw [main_eq h,sub_self,Real.exp_zero,sub_self,mul_zero]

theorem G_delta (h : mat B 2 0 * P B < 0) (t : ℝ) :
    G B (q₀ B) - G B t = (P B / mat B 2 0) * main B t := by
  have hz := main_zero h
  have hm : mat B 2 0 ≠ 0 := left_ne_zero_of_mul h.ne
  unfold main at hz ⊢
  rw [G,G]
  field_simp
  linear_combination -P B * hz

theorem main_linear (h : mat B 2 0 * P B < 0) (hx : |x| ≤ Q) :
    |x - q₀ B - main B x / leading B| ≤
      Real.exp (Q - q₀ B) * |main B x / leading B|^2 := by
  have heq : main B x / leading B = 1 - Real.exp (-(x-q₀ B)) := by
    rw [main_eq h,neg_sub]
    exact mul_div_cancel_left₀ _ (leading_ne h)
  rw [heq,sq_abs]
  exact (exp_remainder _).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans hx) _)) (sq_nonneg _))

def shiftK (B : Op 3) (Q C : ℝ) :=
  Real.exp (Q - q₀ B) * ((C + correctionK B Q)/|leading B|)^2 +
    (C + |P B / mat B 2 0| * (C + correctionK B Q))/|leading B|

theorem shiftK_pos (h : mat B 2 0 * P B < 0) {C : ℝ} (hc : 0 < C) :
    0 < shiftK B Q C := by
  have := abs_pos.mpr (leading_ne h)
  have := correctionK_nonneg B Q
  unfold shiftK
  positivity

theorem shift_bound (h : mat B 2 0 * P B < 0) {C a r : ℝ} (hc : 0 < C)
    (hx : |x| ≤ Q) (ha : 0 ≤ a) (hr : r ≤ a) (hs : a^2 ≤ r)
    (hm : |main B x + a * G B x| ≤ C*r) :
    |x - q₀ B + a * G B (q₀ B) / leading B| ≤ shiftK B Q C * r := by
  have hl := abs_pos.mpr (leading_ne h)
  have hK := correctionK_nonneg B Q
  have hb : |main B x| ≤ (C + correctionK B Q)*a := by
    have hh := abs_sub (main B x + a * G B x) (a * G B x)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg ha] at hh
    linarith only [hh,hm,mul_le_mul_of_nonneg_left hr hc.le,
      mul_le_mul_of_nonneg_left (G_bound B hx) ha]
  have h₁ : |x - q₀ B - main B x / leading B| ≤
      Real.exp (Q - q₀ B) * ((C + correctionK B Q)/|leading B|)^2 * r := by
    apply (main_linear h hx).trans
    rw [abs_div,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hh := div_le_div_of_nonneg_right hb hl.le
    rw [mul_div_right_comm] at hh
    apply (pow_le_pow_left₀ (by positivity) hh 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have h₂ : |main B x + a * G B (q₀ B)| ≤
      (C + |P B / mat B 2 0| * (C + correctionK B Q)) * r := by
    have h₀ : G B (q₀ B) = G B x + P B / mat B 2 0 * main B x := by linarith only [G_delta h x]
    rw [h₀,mul_add,← add_assoc,add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add hm
    rw [abs_mul,abs_of_nonneg ha,abs_mul]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) ha).trans
    linarith only [mul_le_mul_of_nonneg_left hs (show
      0 ≤ |P B / mat B 2 0| * (C + correctionK B Q) by positivity)]
  rw [shiftK,add_mul,show x - q₀ B + a * G B (q₀ B) / leading B =
      (x - q₀ B - main B x / leading B) + (main B x + a * G B (q₀ B))/leading B by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,div_mul_eq_mul_div]
  exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ hl.le)

theorem Window.location (w : Window Q e d) (hv : b 0 < v) (h : mat B 2 0 * P B < 0)
    {C : ℝ} (hc : 0 < C) (hz : D B v e d = 0)
    (hf : |D B v e d/e - fine B e d| ≤ C * Real.sqrt e / z e d ^ 3) :
    |q e d - q₀ B + Real.sqrt e * G B (q₀ B)/(2*Real.pi*P B*z e d)| ≤
      shiftK B Q C * Real.sqrt e / z e d ^ 3 := by
  have hp := w.zpos
  have hh := w.root
  have h₁ : Real.sqrt e / z e d ^ 3 ≤ Real.sqrt e / z e d :=
    div_le_div_of_nonneg_left hh.le hp (pow_le_pow_right₀ w.large
      (show 1 ≤ 3 by decide) |>.trans' (by rw [pow_one]))
  have h₂ : (Real.sqrt e / z e d) ^ 2 ≤ Real.sqrt e / z e d ^ 3 := by
    have ha := (w.domain hv).zh
    field_simp
    linarith
  rw [hz,zero_div,zero_sub,abs_neg,mul_div_assoc] at hf
  have H := shift_bound h hc w.compact (div_nonneg hh.le hp.le) h₁ h₂ hf
  rw [mul_div_assoc (shiftK B Q C)]
  convert H using 3
  unfold leading
  ring

theorem zero_location (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (h : mat B 2 0 * P B < 0) (l m : ℝ) (hl : l < q₀ B) (hm : q₀ B < m) :
    ∃ C > 0, Small fun e => ∃ d, Zero B v e l m d ∧ (∀ f, Zero B v e l m f → f = d) ∧
      |q e d - q₀ B + Real.sqrt e * G B (q₀ B)/(2*Real.pi*P B*z e d)| ≤
        C * Real.sqrt e / z e d ^ 3 := by
  let Q := |l|+|m|
  obtain ⟨C,hc,hf⟩ := fine_expansion hB hv hv' Q
  refine ⟨shiftK B Q C,shiftK_pos h hc,?_⟩
  filter_upwards [hf,window Q,exists_zero hB hv hv' h hl hm,
    zero_unique hB hv hv' (P_nonzero h) l m] with e he hw hz hu
  obtain ⟨d,_,hd⟩ := hz
  have hq := window_width hd.2.1
  exact ⟨d,hd,fun f => hu d f hd,(hw d hd.1 hq).location hv h hc hd.2.2 (he d hd.1 hq)⟩

end Triple
end ReturnLaws
