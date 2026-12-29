module

public import Statement
public import Proofs.Far

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrating from the endpoint with small gap -/

namespace FiniteOrder
variable {a b s t x e c : ℝ} {r : ℕ} {g : ℝ → ℝ}

def byDistance (g : ℝ → ℝ) (e s t : ℝ) (right : Bool) (x : ℝ) :=
  if right then fromLeft g e s (t-x) else toRight g e t (s+x)

theorem distance_cont (cg : ContinuousOn g (Icc s t)) (hst : s ≤ t) (e : ℝ) (d : Bool) :
    ContinuousOn (byDistance g e s t d) (Icc 0 (t-s)) := by
  cases d
  · exact (toRight_cont cg e hst).comp (continuousOn_const.add continuousOn_id)
      (fun _ hx => show s + _ ∈ Icc s t from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  · exact (fromLeft_cont cg e hst).comp (continuousOn_const.sub continuousOn_id)
      (fun _ hx => show t - _ ∈ Icc s t from ⟨by linarith [hx.2],by linarith [hx.1]⟩)

theorem area_distance (cg : ContinuousOn g (Icc s t)) (hst : s ≤ t) (e : ℝ) (d : Bool) :
    area s t e g = ∫ x in (0:ℝ)..t-s, byDistance g e s t d x := by
  cases d
  · change _ = ∫ x in (0:ℝ)..t-s, toRight g e t (s+x)
    rw [intervalIntegral.integral_comp_add_left (toRight g e t),add_zero,add_sub_cancel,area_right]
  · change _ = ∫ x in (0:ℝ)..t-s, fromLeft g e s (t-x)
    rw [intervalIntegral.integral_comp_sub_left (fromLeft g e s),sub_sub_cancel,sub_zero,
      area_left cg e hst]

theorem near_bound (he : 0 < e) (hc : 0 < c) (r : ℕ) (d : Bool) (hx : x ∈ Icc 0 (t-s)) :
    byDistance (model r c s t d) e s t d x ≤ Real.exp 1 * (widthK c * lengthScale r e) := by
  have hst : s ≤ t := by linarith [hx.1,hx.2]
  have hp := mul_pos (widthK_pos hc) (length_pos r he)
  cases d
  · exact discount_integral (model_cont r c s t false).continuousOn
      (fun _ hy => model_nonneg hc r false hy) he
      (show s+x ∈ Icc s t from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      ⟨by linarith [hx.2],le_rfl⟩ hp (model_width hst he hc _ _)
  · exact integral_discount (model_cont r c s t true).continuousOn
      (fun _ hy => model_nonneg hc r true hy) he (left_mem_Icc.mpr hst)
      (show t-x ∈ Icc s t from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      hp (model_width hst he hc _ _)

theorem far_bound (he : 0 < e) (hc : 0 < c) (r : ℕ) (d : Bool)
    (hx : x ∈ Icc (lengthScale r e) (t-s)) :
    byDistance (model r c s t d) e s t d x ≤ e/(c*x^r) := by
  have hp := (length_pos _ he).trans_le hx.1
  cases d
  · apply toRight_far (model_cont r c s t false).continuousOn he (by positivity)
      (by linarith [hx.2])
    intro y hy
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (show x ≤ y-s by linarith [hy.1]) r) hc.le
  · apply fromLeft_far (model_cont r c s t true).continuousOn he (by positivity)
      (by linarith [hx.2])
    intro y hy
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (show x ≤ t-y by linarith [hy.2]) r) hc.le


def areaK (a b c : ℝ) := Real.exp 1 * widthK c + (b-a+1)/c

theorem areaK_pos (hab : a ≤ b) (hc : 0 < c) : 0 < areaK a b c :=
  add_pos (mul_pos (Real.exp_pos _) (widthK_pos hc)) (div_pos (by linarith) hc)

theorem model_area (hr : 1 ≤ r) (he : 0 < e) (hc : 0 < c) (hl : 1 ≤ logScale e)
    (hst : s ≤ t) (hd : t-s ≤ b-a) (d : Bool) :
    area s t e (model r c s t d) ≤ areaK a b c * (lengthScale r e ^ 2 * logFactor r e) := by
  let H := lengthScale r e
  let L := logFactor r e
  let f := byDistance (model r c s t d) e s t d
  have hp : 0 < H := length_pos _ he
  have hL : 1 ≤ L := logFactor_ge r hl
  have lp := one_pos.trans_le hL
  have kw := widthK_pos hc
  have hm : 0 < (b-a+1)/c := div_pos (by linarith) hc
  have cg := (model_cont r c s t d).continuousOn (s := Icc s t)
  have cf : ContinuousOn f (Icc 0 (t-s)) := distance_cont cg hst e d
  have near {u : ℝ} (hu : u ∈ Icc 0 (t-s)) (hu' : u ≤ H) :
      (∫ x in (0:ℝ)..u, f x) ≤ Real.exp 1 * widthK c * (H^2 * L) := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hu.2
    apply (integral_upper_const hu.1 (cf.mono sub)
      (fun x hx => near_bound he hc r d (sub hx))).trans
    rw [sub_zero]
    calc
      _ ≤ H * (Real.exp 1 * (widthK c * H)) * L :=
        (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ Real.exp 1 * (widthK c * H))).trans
          (le_mul_of_one_le_right (by positivity) hL)
      _ = _ := by ring
  rw [area_distance cg hst,areaK,add_mul]
  have hlen := sub_nonneg.mpr hst
  rcases le_total (t-s) H with h|h
  · exact (near ⟨hlen,le_rfl⟩ h).trans (le_add_of_nonneg_right
      (mul_nonneg hm.le (mul_nonneg (sq_nonneg _) lp.le)))
  have hh : H ∈ Icc 0 (t-s) := ⟨hp.le,h⟩
  change (∫ x in (0:ℝ)..t-s, f x) ≤ _
  rw [← integral_cut cf (left_mem_Icc.mpr hlen) hh (right_mem_Icc.mpr hlen)]
  apply add_le_add (near hh le_rfl)
  rw [← mul_assoc]
  apply le_trans _ (far_integral hr he hc hl h hd)
  have cr : ContinuousOn (fun x => e/(c*x^r)) (Icc H (t-s)) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow _))
      (fun _ hx => mul_ne_zero hc.ne' (pow_ne_zero _ (hp.trans_le hx.1).ne'))
  exact intervalIntegral.integral_mono_on h
    ((cf.mono (Icc_subset_Icc hp.le le_rfl)).intervalIntegrable_of_Icc h)
    (cr.intervalIntegrable_of_Icc h) (fun x hx => far_bound he hc r d hx)

end FiniteOrder
end ReturnLaws
