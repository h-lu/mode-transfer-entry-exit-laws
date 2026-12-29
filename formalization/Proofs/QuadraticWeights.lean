module

public import Statement
public import Proofs.NearVariation
public import Proofs.NearWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Regularized integration by parts for quadratic phases -/

namespace Quadratic
open Complex
variable {e x s t M A B U V : ℝ} {κ : ℂ}
  {u v f g : ℝ → ℂ}

def weight (e x : ℝ) := e / (x+Real.sqrt e)
def loss (e x : ℝ) := e / (x+Real.sqrt e)^2
def multiplier (e x : ℝ) := weight e x + Real.sqrt e * loss e x

variable (r : RootRegime e)
include r

theorem weight_pos (hx : 0 ≤ x) : 0 < weight e x :=
  div_pos r.pos (add_pos_of_nonneg_of_pos hx r.root)

theorem loss_pos (hx : 0 ≤ x) : 0 < loss e x :=
  div_pos r.pos (sq_pos_of_pos (add_pos_of_nonneg_of_pos hx r.root))

theorem weight_mono (hs : 0 ≤ s) (hst : s ≤ t) : weight e t ≤ weight e s :=
  div_le_div_of_nonneg_left r.pos.le (add_pos_of_nonneg_of_pos hs r.root)
    (add_le_add_left hst _)

theorem weight_root (hx : 0 ≤ x) : weight e x ≤ Real.sqrt e := by
  apply (weight_mono r le_rfl hx).trans
  rw [weight,zero_add,div_le_iff₀ r.root,Real.mul_self_sqrt r.pos.le]

theorem weight_deriv (hx : 0 ≤ x) :
    HasDerivAt (weight e) (-loss e x) x := by
  have hh := add_pos_of_nonneg_of_pos hx r.root
  have h := (hasDerivAt_const x e).div ((hasDerivAt_id' x).add_const (Real.sqrt e)) hh.ne'
  convert h using 1
  · rfl
  unfold loss
  ring

theorem multiplier_bound (hx : 0 ≤ x) : ‖multiplier e x‖ ≤ 2 * weight e x := by
  have hh := add_pos_of_nonneg_of_pos hx r.root
  have h₀ := weight_pos r hx
  have h₁ := loss_pos r hx
  have hi := r.root
  rw [multiplier,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have eq : (x+Real.sqrt e) * loss e x = weight e x := by
    rw [loss,weight]
    field_simp
  linarith only [eq,mul_nonneg hx h₁.le]

theorem multiplier_deriv (hx : 0 ≤ x) :
    ∃ p, HasDerivAt (multiplier e) p x ∧ ‖p‖ ≤ 3 * loss e x := by
  have hh := add_pos_of_nonneg_of_pos hx r.root
  have hl := loss_pos r hx
  have hd : HasDerivAt (loss e) (-(2*loss e x)/(x+Real.sqrt e)) x := by
    convert ((hasDerivAt_const x e).div (((hasDerivAt_id' x).add_const (Real.sqrt e)).fun_pow 2)
      (pow_ne_zero _ hh.ne')) using 1
    · rfl
    unfold loss
    push_cast
    field_simp
    ring
  refine ⟨_,(weight_deriv r hx).fun_add (hd.const_mul _),?_⟩
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> field_simp <;> linarith [Real.sqrt_nonneg e]

theorem multiplier_identity (hx : 0 ≤ x) :
    multiplier e x * x / e = 1 - loss e x := by
  have hh := add_pos_of_nonneg_of_pos hx r.root
  have he := r.pos
  rw [multiplier,weight,loss]
  field_simp
  linarith only [Real.sq_sqrt he.le]

theorem cweight (hs : 0 ≤ s) : ContinuousOn (weight e) (Icc s t) :=
  fun _ hx => (weight_deriv r (hs.trans hx.1)).continuousAt.continuousWithinAt

theorem closs (hs : 0 ≤ s) : ContinuousOn (loss e) (Icc s t) := by
  apply continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
  exact fun _ hx => pow_ne_zero _ (add_pos_of_nonneg_of_pos (hs.trans hx.1) r.root).ne'

theorem loss_bound (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x in s..t, loss e x) ≤ weight e s := by
  have hd (x : ℝ) (hx : x ∈ uIcc s t) :
      HasDerivAt (fun x => -weight e x) (loss e x) x := by
    rw [uIcc_of_le hst] at hx
    simpa only [neg_neg,Pi.neg_def] using (weight_deriv r (hs.trans hx.1)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((closs r hs).intervalIntegrable_of_Icc hst)]
  linarith only [weight_pos r (hs.trans hst)]

theorem weight_bound (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
    (∫ x in s..t, weight e x) ≤ 2 * (e * logScale e) := by
  have hd (x : ℝ) (hx : x ∈ uIcc s t) :
      HasDerivAt (fun x => e * Real.log (x+Real.sqrt e)) (weight e x) x := by
    rw [uIcc_of_le hst] at hx
    have hh := add_pos_of_nonneg_of_pos (hs.trans hx.1) r.root
    convert (((hasDerivAt_id' x).add_const (Real.sqrt e)).log hh.ne').const_mul e using 1
    rw [weight,mul_one_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cweight r hs).intervalIntegrable_of_Icc hst)]
  have h₁ := Real.log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos (hs.trans hst) r.root)
  have h₂ := Real.log_le_log r.root (le_add_of_nonneg_left hs)
  rw [Real.log_sqrt r.pos.le] at h₂
  have hh : Real.log (t+Real.sqrt e) - Real.log (s+Real.sqrt e) ≤ 2*logScale e := by
    linarith only [h₁,h₂,r.small,r.log,ht,logScale_eq e]
  linarith only [mul_le_mul_of_nonneg_left hh r.pos.le]

end Quadratic
end ReturnLaws
