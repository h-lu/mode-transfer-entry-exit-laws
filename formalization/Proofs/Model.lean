module

public import Statement
public import Proofs.Length

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Width and endpoint integrals for the one-sided power model -/

namespace FiniteOrder
variable {r : ℕ} {a b s t e c x : ℝ} {g : ℝ → ℝ}

theorem model_cont (r : ℕ) (c a b : ℝ) (right : Bool) : Continuous (model r c a b right) := by
  unfold model
  cases right <;> simp <;> fun_prop

theorem model_nonneg (hc : 0 < c) (r : ℕ) (right : Bool) (hx : x ∈ Icc a b) :
    0 ≤ model r c a b right x := by
  apply mul_nonneg hc.le
  apply pow_nonneg
  split
  · exact sub_nonneg.mpr hx.2
  · exact sub_nonneg.mpr hx.1

def widthK (c : ℝ) := 2 + 1/c

theorem widthK_pos (hc : 0 < c) : 0 < widthK c := by unfold widthK; positivity

theorem model_width (hab : a ≤ b) (he : 0 < e) (hc : 0 < c) (r : ℕ) (right : Bool) :
    width a b e (model r c a b right) ≤ widthK c * lengthScale r e := by
  let H := lengthScale r e
  let g := model r c a b right
  have hp : 0 < H := length_pos _ he
  have cg : ContinuousOn g (Icc a b) := (model_cont _ _ _ _ _).continuousOn
  apply width_le hab he.le
  intro s hs t ht hm
  rw [widthK,add_mul]
  rcases le_total (s+H) (t-H) with h|h
  · have h1 : a ≤ s+H := by linarith [hs.1]
    have h2 : t-H ≤ b := by linarith [ht.2]
    have low : ((t-H)-(s+H)) * (c * H^r) ≤ e := by
      apply le_trans _ ((integral_subinterval cg (fun _ hx => model_nonneg hc r right hx)
        hs.1 (by linarith : s ≤ s+H) h (by linarith : t-H ≤ t) ht.2).trans hm)
      apply integral_lower_const h (cg.mono (Icc_subset_Icc h1 h2))
      intro x hx
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply pow_le_pow_left₀ hp.le
      split <;> linarith [hx.1,hx.2,hs.1,ht.2]
    have eq : (1/c*H) * (c * H^r) = e := by
      calc
        _ = H^r * H := by field_simp
        _ = _ := length_pow_mul r he
    have hh := le_of_mul_le_mul_right (low.trans_eq eq.symm) (by positivity : 0 < c*H^r)
    change t-s ≤ 2*H + (1/c)*H
    linarith
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hp.le)
    change t-s ≤ 2*H
    linarith

theorem constant_discount (cg : ContinuousOn g (Icc s t)) (he : 0 < e)
    (_hc : 0 < c) (hst : s ≤ t) (hl : ∀ x ∈ Icc s t, c ≤ g x) :
    discount g e t s ≤ Real.exp (0-(t-s)/(e/c)) := by
  unfold discount
  have h := integral_lower_const hst cg hl
  rw [Real.exp_le_exp,zero_sub,div_div_eq_mul_div,← neg_div]
  exact div_le_div_of_nonneg_right (neg_le_neg h) he.le

theorem toRight_far (cg : ContinuousOn g (Icc s t)) (he : 0 < e)
    (hc : 0 < c) (hst : s ≤ t) (hl : ∀ x ∈ Icc s t, c ≤ g x) :
    toRight g e t s ≤ e/c := by
  have h := decay_left (div_pos he hc) hst (discount_cont cg e (left_mem_Icc.mpr hst))
    (C := 0) (fun x hx => constant_discount (cg.mono (Icc_subset_Icc le_rfl hx.2)) he hc
      hx.1 (fun y hy => hl y ⟨hy.1,hy.2.trans hx.2⟩))
  simpa [toRight] using h

theorem fromLeft_far (cg : ContinuousOn g (Icc s t)) (he : 0 < e)
    (hc : 0 < c) (hst : s ≤ t) (hl : ∀ x ∈ Icc s t, c ≤ g x) :
    fromLeft g e s t ≤ e/c := by
  have h := decay_right (div_pos he hc) hst (discount_rev_cont cg e (right_mem_Icc.mpr hst))
    (C := 0) (fun x hx => constant_discount (cg.mono (Icc_subset_Icc hx.1 le_rfl)) he hc
      hx.2 (fun y hy => hl y ⟨hx.1.trans hy.1,hy.2⟩))
  simpa [fromLeft] using h

end FiniteOrder
end ReturnLaws
