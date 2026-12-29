module

public import Statement
public import Proofs.ZeroRoot

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Small variation of the physical radius -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

def logRadius (D : Oscillator) (j : ℤ) (x : ℂ) :=
  Real.log (price j x) - Real.log ‖D.aStar‖ + (x.re - 7/2*price j x)

theorem radius_eq (D : Oscillator) (j : ℤ) (x : ℂ) :
    D.radius j x = price j x/‖D.aStar‖ * Real.exp (x.re - 7*price j x/2) := rfl

theorem radius_log (ha : D.aStar ≠ 0) (hp : 0 < price j x) :
    D.radius j x = Real.exp (logRadius D j x) := by
  rw [radius_eq,logRadius,Real.exp_add,Real.exp_sub (Real.log (price j x)),Real.exp_log hp,
    Real.exp_log (norm_pos_iff.mpr ha),div_mul_eq_mul_div (7:ℝ)]

theorem radius_differential (ha : D.aStar ≠ 0) (hp : 1 ≤ price j x)
    (hs : ContDiffAt ℝ ∞ (price j) x) (hb : ‖fderiv ℝ (price j) x‖ ≤ K) :
    ContDiffAt ℝ ∞ (D.radius j) x ∧
    ‖fderiv ℝ (D.radius j) x‖ ≤ D.radius j x*(5*K+1) := by
  have hp' := one_pos.trans_le hp
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have he : D.radius j =ᶠ[𝓝 x] Real.exp ∘ logRadius D j := by
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hp')] with y hy
    exact radius_log ha hy
  have hr : ContDiffAt ℝ ∞ (fun x : ℂ => x.re) x := reCLM.contDiff.contDiffAt
  constructor
  · apply ContDiffAt.congr_of_eventuallyEq _ he
    exact ((((hs.log hp'.ne').sub contDiffAt_const).add
      (hr.sub (contDiffAt_const.mul hs))).exp)
  have hh := (((hd.log hp'.ne').sub_const (Real.log ‖D.aStar‖)).fun_add
    (reCLM.hasFDerivAt.fun_sub (hd.const_mul (7/2)))).exp
  rw [he.fderiv_eq]
  rw [show fderiv ℝ (Real.exp ∘ logRadius D j) x = _ from hh.fderiv,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),radius_log ha hp']
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le _ _).trans
  apply (add_le_add (le_refl _) (norm_sub_le _ _)).trans
  rw [norm_smul,norm_smul,reCLM_norm,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp'),
    abs_of_pos (by norm_num : (0:ℝ) < 7/2)]
  linarith only [hb,norm_nonneg (fderiv ℝ (price j) x),
    mul_le_of_le_one_left (norm_nonneg (fderiv ℝ (price j) x)) (inv_le_one_of_one_le₀ hp)]


theorem radius_small (ha : D.aStar ≠ 0) (hK : 0 < K) (L : ℝ) :
    ∀ᶠ j : ℤ in atTop, ∀ x : ℂ, ‖x‖ ≤ L → (j:ℝ)/2 ≤ price j x → price j x ≤ 4*j →
    0 < D.radius j x ∧ D.radius j x*(5*K+1) ≤ 1/(j:ℝ) := by
  have ha' := norm_pos_iff.mpr ha
  filter_upwards [one_over.eventually
      (ScaleLimit.exponential one_pos (4/‖D.aStar‖*(5*K+1)) 2),
    (tendsto_intCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*L)),
    rate_bound] with j hh hj hb
  have hp := hb.1
  rw [neg_div,one_div_one_div,Real.rpow_two] at hh
  intro x hx hl hu
  have hpos := (half_pos hp).trans_le hl
  have he : Real.exp (x.re - 7*price j x/2) ≤ Real.exp (-j) := by
    rw [Real.exp_le_exp]; linarith only [hl,hx,hj,re_le_norm x,hp]
  rw [radius_eq]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*j/‖D.aStar‖ * Real.exp (-j) * (5*K+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right hu ha'.le)
        he (Real.exp_pos _).le (by positivity)) (by positivity)
    _ = (4/‖D.aStar‖*(5*K+1) * Real.exp (-j)) * j := by ring
    _ ≤ (1/(j:ℝ))^2 * j := mul_le_mul_of_nonneg_right hh.le hp.le
    _ = _ := by field_simp

theorem radius_bounds (ha : D.aStar ≠ 0) (w : ℂ) :
    ∀ᶠ j : ℤ in atTop, ∀ x ∈ closedBall w 1, ContDiffAt ℝ ∞ (D.radius j) x ∧
      0 < D.radius j x ∧ D.radius j x ≤ rate j ∧ ‖fderiv ℝ (D.radius j) x‖ ≤ rate j := by
  let L := ‖w‖+3
  have hL : 0 < L := by unfold L; positivity
  have hK : 0 < spanR L := by unfold spanR; positivity
  filter_upwards [Base.tiny (window hL),radius_small ha hK L,rate_bound,
    eventually_gt_atTop (1:ℤ)] with j h₁ h₂ h₃ hj
  obtain ⟨e,ν,hb⟩ := reference hj
  have hw := h₁ e ν hb j ν hb
  intro x hx
  have hx' : ‖x‖ + 1 < L := by
    rw [mem_closedBall,dist_eq_norm] at hx
    unfold L; linarith only [hx,norm_le_norm_add_norm_sub' x w]
  have hx'' : x ∈ ball (0:ℂ) L := by rw [mem_ball,dist_zero_right]; linarith
  have hr := hw.range (ball_subset_closedBall hx'')
  obtain ⟨hr₁,hr₂⟩ := h₂ x (by linarith) hr.1 hr.2
  have hp : 1 ≤ price j x := by
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j from hj)
    linarith only [hr.1,hj']
  obtain ⟨hs,hd⟩ := radius_differential ha hp (hw.price_smooth hx'') (hw.price_bound hx')
  exact ⟨hs,hr₁,(le_mul_of_one_le_right hr₁.le (by linarith only [hK])).trans
    (hr₂.trans h₃.2),hd.trans (hr₂.trans h₃.2)⟩


theorem physical_norm (ha : D.aStar ≠ 0) (hq : Coord j x e ν) :
    ‖response D j x‖ = D.radius j x * ‖D.Y e ν 4‖ := by
  have he := hq.1
  have hA := norm_pos_iff.mpr ha
  have hh : price j x = 1/e := by rw [price,hq.params]
  rw [response,norm_smul,norm_inv,norm_neg,radius_eq,hh,hq.norm D,
    show x.re-7*(1/e)/2 = -(7*(1/e)/2-x.re) by ring,Real.exp_neg]
  field_simp

theorem response_zero (ha : D.aStar ≠ 0) (hq : Coord j x e ν) :
    response D j x 1 = 0 ↔ D.Y e ν 4 1 = 0 := by
  have he := Real.sqrt_pos.mpr hq.1
  simp [response,rescaled,hq.params,scaled,shifted,real_smul,ha,he.ne']

end Atlas
end Oscillator
end ReturnLaws
