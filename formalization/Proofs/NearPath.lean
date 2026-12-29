module

public import Statement
public import Proofs.NearDuhamel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The exact phase of a direct transfer -/

namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}

theorem Hyp.left_rate (h : D.Hyp u v M c ν) (hc : 0 < c)
    (hx : x ∈ Icc (-u) v) (hz : x ≤ 0) :
    D.rate x = (D.μ 0 x).re := by
  have hg := (h.re_left hx hz).trans (mul_nonpos_of_nonneg_of_nonpos hc.le hz)
  rw [g,sub_re] at hg
  exact max_eq_left (sub_nonpos.mp hg)

theorem Hyp.right_rate (h : D.Hyp u v M c ν) (hc : 0 < c)
    (hx : x ∈ Icc (-u) v) (hz : 0 ≤ x) :
    D.rate x = (D.μ 1 x).re := by
  have hg := (mul_nonneg hc.le hz).trans (h.re_right hx hz)
  rw [g,sub_re] at hg
  exact max_eq_right (sub_nonneg.mp hg)

theorem dominant_diagonal (D : Oscillation) (e : ℝ) (i : Fin 2) (x : ℝ)
    (hr : D.rate x = (D.μ i x).re) :
    D.diagonal e i x = I * ↑(D.μ i x).im / e + D.b i i x := by
  rw [diagonal,orderZero,hr,show D.μ i x - ↑(D.μ i x).re = I * ↑(D.μ i x).im by
    exact sub_eq_iff_eq_add.mpr (by rw [mul_comm,add_comm,re_add_im])]

theorem Hyp.normalizer (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (e : ℝ) :
    D.Z u v e = D.kernel e 1 v 0 * D.kernel e 0 0 (-u) := by
  have h₀ := center hu hv
  unfold Z kernel
  rw [mul_comm,← exp_add]
  dsimp only
  apply congrArg exp
  apply congrArg₂ (· + ·)
  · refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le h₀.1] at hx
    exact (D.dominant_diagonal e 0 x (h.left_rate hc ⟨hx.1,hx.2.trans hv.le⟩ hx.2)).symm
  · refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hv.le] at hx
    exact (D.dominant_diagonal e 1 x (h.right_rate hc ⟨h₀.1.trans hx.1,hx.2⟩ hx.1)).symm

theorem normalizer_ne (D : Oscillation) (u v e : ℝ) : D.Z u v e ≠ 0 := exp_ne_zero _

theorem Hyp.leading_kernel (h : D.Hyp u v M c ν) (hm : 0 < M) (e : ℝ)
    (i : Fin 2) (hs : s ∈ Icc (-u) v) (ht : t ∈ Icc (-u) v)
    (hr : ∀ x ∈ uIcc s t, D.rate x = (D.μ i x).re) :
    ‖D.kernel e i t s‖ ≤ kernelK u v M := by
  apply (h.kernel_le hm e i ht hs).trans
  have he : (∫ x in s..t, D.gap i x) = 0 := by
    have hz : EqOn (D.gap i) (fun _ => 0) (uIcc s t) := by
      intro x hx
      exact sub_eq_zero.mpr (hr x hx)
    rw [intervalIntegral.integral_congr hz]
    simp
  rw [discount,he]
  simp


theorem Hyp.inv_normalizer (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hc : 0 < c) (e : ℝ) :
    ‖(D.Z u v e)⁻¹‖ ≤ kernelK u v M ^ 2 := by
  have h₀ := center hu hv
  have ha := left_mem_Icc.mpr (band hu hv).le
  have hb := right_mem_Icc.mpr (band hu hv).le
  have hi : (D.Z u v e)⁻¹ = D.kernel e 0 (-u) 0 * D.kernel e 1 0 v := by
    apply inv_eq_of_mul_eq_one_right
    rw [h.normalizer hu hv hc,mul_assoc _ _ (_ * _),← mul_assoc (D.kernel e 0 0 (-u)),
      h.kernel_chain _ _ h₀ ha h₀,kernel_self,one_mul,h.kernel_chain _ _ hb h₀ hb,kernel_self]
  rw [hi,norm_mul,sq]
  refine mul_le_mul (h.leading_kernel hm e 0 h₀ ha ?_)
    (h.leading_kernel hm e 1 hb h₀ ?_) (norm_nonneg _) (kernelK_pos _ _ _).le
  · intro x hx
    rw [uIcc_comm,uIcc_of_le h₀.1] at hx
    exact h.left_rate hc ⟨hx.1,hx.2.trans hv.le⟩ hx.2
  · intro x hx
    rw [uIcc_comm,uIcc_of_le hv.le] at hx
    exact h.right_rate hc ⟨h₀.1.trans hx.1,hx.2⟩ hx.1

theorem Hyp.ratio (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (e : ℝ) (hx : x ∈ Icc (-u) v) :
    D.kernel e 1 0 x * D.kernel e 0 x 0 =
      exp (∫ t in (0 : ℝ)..x, D.b 0 0 t - D.b 1 1 t) * exp (D.fullPhase e x) := by
  have h₀ := center hu hv
  have hg := (h.gap (band hu hv)).1.continuousOn
  have hb := (h.diffBound (band hu hv)).1.continuousOn
  unfold diff at hb
  rw [kernel,kernel,← exp_add,← exp_add,intervalIntegral.integral_symm 0 x,add_comm,← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (cII (h.c_diag e 0) h₀ hx) (cII (h.c_diag e 1) h₀ hx),
    fullPhase,neg_div,← sub_eq_add_neg,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (cII hb h₀ hx) (cII (hg.div_const _) h₀ hx)]
  apply congrArg exp
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [diagonal,orderZero,g]
  ring


def incident (D : Oscillation) (u e : ℝ) (y : ℂ) (x : ℝ) := D.kernel e 0 x (-u) * y

def defect (D : Oscillation) (u e : ℝ) (y : ℂ) (x : ℝ) :=
  D.wave u e y 0 x - D.incident u e y x

theorem Hyp.c_incident (h : D.Hyp u v M c ν) (e : ℝ) (y : ℂ) :
    ContinuousOn (D.incident u e y) (Icc (-u) v) := by
  intro x hx
  exact (Volterra.primitive (h.c_diag e 0) (left_mem_Icc.mpr (hx.1.trans hx.2))
    hx).cexp.continuousWithinAt.mul continuousWithinAt_const

theorem Hyp.c_defect (h : D.Hyp u v M c ν) (he : 0 < e) (y : ℂ) :
    ContinuousOn (D.defect u e y) (Icc (-u) v) :=
  (h.c_wave he y 0).sub (h.c_incident _ y)

theorem Hyp.direct_phase (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (e : ℝ) (y : ℂ) (hx : x ∈ Icc (-u) v) :
    D.feed e 1 v (D.incident u e y) x = D.Z u v e * D.pathFn e x * y := by
  have ha := left_mem_Icc.mpr (band hu hv).le
  have hb := right_mem_Icc.mpr (band hu hv).le
  have h₀ := center hu hv
  rw [feed,incident,other_one,← h.kernel_chain e 1 hb h₀ hx,← h.kernel_chain e 0 hx h₀ ha,
    h.normalizer hu hv hc,pathFn,H,mul_assoc (D.b _ _ x),← h.ratio hu hv e hx]
  ring

theorem Hyp.path_sub (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (he : 0 < e) (y : ℂ) :
    (∫ x in (-u)..v, D.feed e 1 v (D.wave u e y 0) x) -
      D.Z u v e * (∫ t in (-u)..v, D.pathFn e t) * y =
      ∫ x in (-u)..v, D.feed e 1 v (D.defect u e y) x := by
  have ha := left_mem_Icc.mpr (band hu hv).le
  have hb := right_mem_Icc.mpr (band hu hv).le
  have eq : D.Z u v e * (∫ t in (-u)..v, D.pathFn e t) * y =
      ∫ x in (-u)..v, D.feed e 1 v (D.incident u e y) x := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr (fun x hx =>
      (h.direct_phase hu hv hc e y (uIcc_subset_Icc ha hb hx)).symm)
  rw [eq,← intervalIntegral.integral_sub
    (cII (h.c_feed e 1 hb (h.c_wave he y 0)) ha hb)
    (cII (h.c_feed e 1 hb (h.c_incident e y)) ha hb)]
  exact intervalIntegral.integral_congr (fun x _ => by simp only [feed,defect,mul_sub])


def transferK (u v M c A : ℝ) := kernelK u v M ^ 2 * A + pathK u v M c

theorem Hyp.transfer (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hc : 0 < c) (he : 0 < e) (hy : ‖y‖ = 1)
    (hh : Real.sqrt e ≤ 1) (hl : 1 ≤ logScale e) {A : ℝ}
    (hA : ‖D.wave u e y 1 v - D.Z u v e * (∫ t in (-u)..v, D.pathFn e t) * y‖ ≤
      A * Real.sqrt e ^ 3 * logScale e) :
    ‖(D.Z u v e)⁻¹ * D.V₂₁ u v e y - D.nearValue (Real.sqrt e) (ν/Real.sqrt e) * y‖ ≤
      transferK u v M c A * Real.sqrt e ^ 3 * logScale e := by
  let H := Real.sqrt e
  let J := ∫ t in (-u)..v, D.pathFn e t
  have hp : 0 < H := Real.sqrt_pos.mpr he
  have hJ := h.path_estimate hu hv hm hc hp hh
  rw [show H^2 = e from Real.sq_sqrt he.le] at hJ
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J*y) _).trans
  rw [transferK,add_mul,add_mul]
  apply add_le_add
  · rw [show (D.Z u v e)⁻¹ * D.V₂₁ u v e y - J * y =
        (D.Z u v e)⁻¹ * (D.wave u e y 1 v - D.Z u v e * J * y) by
          rw [mul_sub,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (D.normalizer_ne _ _ _),one_mul]
          rfl,norm_mul]
    have hb := h.inv_normalizer hu hv hm hc e
    rw [mul_assoc (_ ^ 2),mul_assoc (_ ^ 2)]
    exact mul_le_mul hb hA (norm_nonneg _) (sq_nonneg _)
  · rw [← sub_mul,norm_mul,hy,mul_one]
    exact hJ.trans (le_mul_of_one_le_right
      (mul_nonneg (pathK_pos _ _ _ _).le (by positivity)) hl)

end Oscillation
end ReturnLaws
