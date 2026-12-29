module

public import Statement
public import Proofs.QuadraticWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A uniform nonstationary-phase estimate including the endpoint zero -/

namespace Quadratic
open Complex
variable {e x s t M A B U V : ℝ} {κ : ℂ}
  {u v f g : ℝ → ℂ}

def approx (κ : ℂ) (e : ℝ) (u v : ℝ → ℂ) (x : ℝ) :=
  (multiplier e x:ℂ) * (u x * v x) / κ

theorem approx_bound (r : RootRegime e) (hk : 1 ≤ ‖κ‖) (hx : 0 ≤ x)
    (hu : ‖u x‖ ≤ 1) (hv : ‖v x‖ ≤ A) :
    ‖approx κ e u v x‖ ≤ 2 * weight e x * A := by
  rw [approx,norm_div,norm_mul,norm_mul,norm_real]
  apply (div_le_self (by positivity) hk).trans
  exact mul_le_mul (multiplier_bound r hx)
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hv)
    (by positivity) (mul_nonneg (by norm_num) (weight_pos r hx).le)

theorem approx_deriv (r : RootRegime e) (hk : 1 ≤ ‖κ‖) (hx : 0 ≤ x)
    (hu : ‖u x‖ ≤ 1) (hv : ‖v x‖ ≤ A)
    (h₁ : HasDerivAt u (κ*x/e * u x) x)
    {y : ℂ} (h₂ : HasDerivAt v y x) (hy : ‖y‖ ≤ B) :
    ∃ p, HasDerivAt (approx κ e u v) p x ∧
      ‖p - u x * v x‖ ≤ 4 * A * loss e x + 2 * B * weight e x := by
  obtain ⟨p,hp,hn⟩ := multiplier_deriv r hx
  have hw := weight_pos r hx
  have hl := loss_pos r hx
  have hn' := (norm_nonneg _).trans hv
  have hb := (norm_nonneg _).trans hy
  have h₀ := (mul_le_of_le_one_left (norm_nonneg (v x)) hu).trans hv
  have hg := (mul_le_of_le_one_left (norm_nonneg y) hu).trans hy
  refine ⟨_,(hp.ofReal_comp.fun_mul (h₁.fun_mul h₂)).div_const κ,?_⟩
  have he : (e:ℂ) ≠ 0 := ofReal_ne_zero.mpr r.pos.ne'
  have hκ : κ ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hk)
  have hi : (multiplier e x:ℂ) * x / e = 1 - (loss e x:ℂ) := by
    exact_mod_cast multiplier_identity r hx
  have heq : ((p:ℂ) * (u x * v x) + multiplier e x *
      (κ*x/e * u x * v x + u x * y)) / κ - u x * v x =
      ((p:ℂ) * (u x * v x) + multiplier e x * (u x*y)) / κ - loss e x * (u x*v x) := by
    field_simp at hi ⊢
    linear_combination (κ*u x*v x)*hi
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_mul (loss e x:ℂ),norm_real,Real.norm_eq_abs,abs_of_pos hl]
  apply (add_le_add (div_le_self (norm_nonneg _) hk) le_rfl).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,norm_real]
  linarith only [mul_le_mul hn h₀ (by positivity) (by positivity),
    mul_le_mul (multiplier_bound r hx) hg (by positivity) (by positivity),
    mul_le_mul_of_nonneg_left h₀ hl.le]

theorem parts (r : RootRegime e) (hk : 1 ≤ ‖κ‖) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
    (hu : ∀ x ∈ Icc s t, ‖u x‖ ≤ 1 ∧ HasDerivAt u (κ*x/e * u x) x)
    (hv : ∀ x ∈ Icc s t, ‖v x‖ ≤ A ∧ ∃ y, HasDerivAt v y x ∧ ‖y‖ ≤ B) :
    ‖∫ x in s..t, u x * v x‖ ≤ 8*A*weight e s + 4*B*(e * logScale e) := by
  have ha := left_mem_Icc.mpr hst
  have hb := right_mem_Icc.mpr hst
  have hA := (norm_nonneg _).trans (hv s ha).1
  obtain ⟨_,_,hh⟩ := (hv s ha).2
  have hB := (norm_nonneg _).trans hh
  let P := approx κ e u v
  let L := fun x => 4*A*loss e x
  let W := fun x => 2*B*weight e x
  have cL : ContinuousOn L (Icc s t) := continuousOn_const.mul (closs r hs)
  have cW : ContinuousOn W (Icc s t) := continuousOn_const.mul (cweight r hs)
  have hc : ContinuousOn (fun x => u x * v x) (Icc s t) := by
    intro x hx
    obtain ⟨_,hy,_⟩ := (hv x hx).2
    exact ((hu x hx).2.fun_mul hy).continuousAt.continuousWithinAt
  have hr : ‖P t - P s - ∫ x in s..t, u x * v x‖ ≤
      ∫ x in s..t, L x+W x := by
    apply norm_residual ha hb hst hc (cL.fun_add cW)
    intro x hx
    obtain ⟨y,h₁,h₂⟩ := (hv x hx).2
    obtain ⟨p,hp,h⟩ := approx_deriv r hk (hs.trans hx.1) (hu x hx).1 (hv x hx).1
      (hu x hx).2 h₁ h₂
    exact ⟨p,hp.hasDerivWithinAt,h⟩
  rw [intervalIntegral.integral_add (cL.intervalIntegrable_of_Icc hst)
    (cW.intervalIntegrable_of_Icc hst)] at hr
  unfold L W at hr
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hr
  have h₁ : ‖P s‖ ≤ 2*weight e s*A := approx_bound r hk hs (hu _ ha).1 (hv _ ha).1
  have h₂ : ‖P t‖ ≤ 2*weight e s*A := (approx_bound r hk (hs.trans hst)
    (hu _ hb).1 (hv _ hb).1).trans (by gcongr; exact weight_mono r hs hst)
  have hh' := norm_sub_le (P t-P s) (P t-P s - ∫ x in s..t, u x*v x)
  rw [sub_sub_cancel] at hh'
  linarith only [hh',hr,h₁,h₂,norm_sub_le (P t) (P s),
    mul_le_mul_of_nonneg_left (loss_bound r hs hst) hA,
    mul_le_mul_of_nonneg_left (weight_bound r hs ht hst) hB]

end Quadratic
end ReturnLaws
