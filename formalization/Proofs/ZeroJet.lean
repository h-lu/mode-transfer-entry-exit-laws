module

public import Statement
public import Proofs.ZeroLocalization
public import Proofs.ZeroPolar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Normalization and quantitative derivative at a limiting zero -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

def response (D : Oscillator) (j : ℤ) (x : ℂ) : Planes :=
  (-D.aStar)⁻¹ • D.rescaled j x

def component (i : Fin 2) : Planes →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i

theorem component_le (v : Planes) (i : Fin 2) : ‖v i‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [planes_sq]
  fin_cases i <;> simp

theorem norm_sum (v : Planes) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [planes_sq]; nlinarith only [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]

theorem coord_deriv {f : ℂ → Planes} (hf : DifferentiableAt ℝ f x) (u : ℂ) (i : Fin 2) :
    fderiv ℝ (fun y => f y i) x u = fderiv ℝ f x u i := by
  have hh := ((component i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hh u

theorem response_parts (ha : D.aStar ≠ 0) (hw : D.Center w) (j : ℤ) (x : ℂ) :
    response D j x 0 = (-D.aStar)⁻¹ * part D j 0 x ∧
    response D j x 1 = exp (conjCLE (x-w)) - 1 + (-D.aStar)⁻¹ * remainder D j x := by
  refine ⟨rfl,?_⟩
  change (-D.aStar)⁻¹ * part D j 1 x = _
  rw [part_eq,lead_from hw]
  field_simp
  ring

theorem response_diffs (ha : D.aStar ≠ 0) (hw : D.Center w)
    (hf : DifferentiableAt ℝ (response D j) x)
    (hh : DifferentiableAt ℝ (part D j 0) x) (hr : DifferentiableAt ℝ (remainder D j) x)
    (u : ℂ) :
    fderiv ℝ (response D j) x u 0 = (-D.aStar)⁻¹ * fderiv ℝ (part D j 0) x u ∧
    fderiv ℝ (response D j) x u 1 = exp (conjCLE (x-w)) * conjCLE u +
      (-D.aStar)⁻¹ * fderiv ℝ (remainder D j) x u := by
  rw [← coord_deriv hf,← coord_deriv hf,funext (fun y => (response_parts ha hw j y).1),
    funext (fun y => (response_parts ha hw j y).2)]
  constructor
  · rw [(hh.hasFDerivAt.const_mul _).fderiv]
    rfl
  have hd := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const w)).cexp
  exact DFunLike.congr_fun ((hd.sub_const 1).add (hr.hasFDerivAt.const_mul (-D.aStar)⁻¹)).fderiv u

structure Jet (Z : ℂ → Planes) (w : ℂ) (η : ℝ) : Prop where
  init : ‖Z w‖ ≤ η
  smooth : ∀ x ∈ closedBall w 1, ContDiffAt ℝ ∞ Z x
  bound : ∀ x ∈ closedBall w 1, ∀ u, ‖fderiv ℝ Z x u - line u‖ ≤ (η+2*dist x w)*‖u‖

theorem jet_of_uniform (hD : D.Analytic) (hw : D.Center w)
    (h : Uniform D j e ν C L) (hL : ‖w‖+2 < L) (hc : 0 < C) :
    Jet (response D j) w (2*‖(-D.aStar)⁻¹‖*(C*(e*logScale e))) := by
  have hx (x) (hx : x ∈ closedBall w 1) : ‖x‖ + 1 < L := by
    rw [mem_closedBall,dist_eq_norm] at hx
    linarith only [hL,hx,norm_le_norm_add_norm_sub' x w]
  have hZ (x) (hx' : x ∈ closedBall w 1) : ContDiffAt ℝ ∞ (response D j) x := by
    have hy : x ∈ ball (0:ℂ) L := by
      rw [mem_ball,dist_zero_right]; linarith only [hx x hx']
    exact (contDiffAt_const (c := (-D.aStar)⁻¹)).smul (h.1.rescaled_smooth hD.holomorphic hy)
  have hb := mul_le_mul_of_nonneg_left h.1.root.le_log hc.le
  have hi := norm_nonneg (-D.aStar)⁻¹
  refine ⟨?_,hZ,?_⟩
  · obtain ⟨hh,hr⟩ := extensions h hD.holomorphic (Nat.cast_nonneg 0) (x := w)
      (by rw [Nat.cast_zero]; linarith)
    have h₁ := (cauchy hh le_rfl).trans hb
    have h₂ := cauchy hr le_rfl
    rw [norm_iteratedFDeriv_zero] at h₁ h₂
    apply (norm_sum _).trans
    obtain ⟨h₃,h₄⟩ := response_parts (a_ne hD) hw j w
    rw [h₃,h₄,sub_self,map_zero,exp_zero,sub_self,zero_add,norm_mul,norm_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ hi,mul_le_mul_of_nonneg_left h₂ hi]
  intro x hx' u
  obtain ⟨hh,hr⟩ := extensions h hD.holomorphic (Nat.cast_nonneg 1) (x := x)
    (by rw [Nat.cast_one]; exact hx x hx')
  have h₁ := (cauchy hh le_rfl).trans hb
  have h₂ := cauchy hr le_rfl
  rw [norm_iteratedFDeriv_one] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := response_diffs (a_ne hD) hw ((hZ x hx').differentiableAt (by simp))
    ((hh.smooth (by simp)).differentiableAt (by simp))
    ((hr.smooth (by simp)).differentiableAt (by simp)) u
  have hh' : ‖conjCLE (x-w)‖ = dist x w := by rw [dist_eq_norm]; exact norm_conj _
  have hd := norm_exp_sub_one_le (hh'.trans_le (mem_closedBall.mp hx'))
  rw [hh'] at hd
  apply (norm_sum _).trans
  rw [PiLp.sub_apply,PiLp.sub_apply,line,pair_fst,pair_snd,sub_zero,h₃,h₄,norm_mul,
    add_sub_right_comm,← sub_one_mul]
  apply (add_le_add (le_refl _) (norm_add_le _ _)).trans
  rw [norm_mul,norm_mul,show ‖conjCLE u‖ = ‖u‖ by simp]
  linarith only [mul_le_mul_of_nonneg_right hd (norm_nonneg u),
    mul_le_mul_of_nonneg_left ((fderiv ℝ (part D j 0) x).le_of_opNorm_le h₁ u) hi,
    mul_le_mul_of_nonneg_left ((fderiv ℝ (remainder D j) x).le_of_opNorm_le h₂ u) hi]

theorem Jet.mono {Z : ℂ → Planes} (h : Jet Z w η) (hη : η ≤ σ) : Jet Z w σ :=
  ⟨h.init.trans hη,h.smooth,fun x hx u => (h.bound x hx u).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hη _) (norm_nonneg _))⟩

theorem jets (hD : D.Analytic) (hw : D.Center w) :
    ∃ K > 0, ∀ᶠ j : ℤ in atTop, Jet (response D j) w (K*rate j) := by
  let L := ‖w‖ + 3
  obtain ⟨C,hC,h⟩ := plentiful hD.holomorphic (show 0 < L by unfold L; positivity)
  have ha := norm_pos_iff.mpr (inv_ne_zero (neg_ne_zero.mpr (a_ne hD)))
  refine ⟨4*‖(-D.aStar)⁻¹‖*C,by positivity,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨e,ν,hu⟩ := hj
  have hb := hu.1.base
  apply (jet_of_uniform hD hw hu (by unfold L; linarith) hC).mono
  have he := mul_le_mul hb.e_bound hb.log_bound hu.1.root.log_pos.le (one_div_pos.mpr hb.jpos).le
  unfold rate
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC.le)
    (show 0 ≤ 2*‖(-D.aStar)⁻¹‖ by positivity))
  exact le_of_eq (by ring)

end Atlas
end Oscillator
end ReturnLaws
