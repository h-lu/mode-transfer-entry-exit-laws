module

public import Statement
public import Proofs.NestedTriple
public import Proofs.GaussianTriple
public import Proofs.TripleScaling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## All three directed excursions at order three -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian

theorem three_nested (e d v : ℝ) (i j : Fin 3) :
    three e d i j v = nested (-2) v (weight e d 2 j) (weight e d j i) (weight e d i 0) := by
  simp only [three,two,one,step,mul_one,nested]

theorem three_first (he : 0 < e) (d v : ℝ) :
    three e d 1 0 v = Real.sqrt e ^ 3 *
      triangleMass (z e d) (scaled e (-2)) (scaled e v) := by
  let Z := z e d
  let F := fun x => φ x ^ 2
  let K := fun x => φ (x+Z)
  let J := fun x => (φ (x+Z))⁻¹
  have hk := nested.factors (-2) v 1 (scaleFactor Z)⁻¹ (scaleFactor Z)
    (fun x => F (scaled e x)) (fun x => J (scaled e x)) (fun x => K (scaled e x))
  have hs : scaleFactor Z ≠ 0 := Real.exp_ne_zero _
  rw [one_mul,inv_mul_cancel₀ hs,one_mul,nested.scale _ _ (rescale he) F J K] at hk
  rw [three_nested]
  refine Eq.trans ?_ hk
  congr 1
  · ext x
    rw [weight₂₀ he,one_mul]
  · ext x
    rw [weight_rev,weight₁₀ he,mul_inv]
  · ext x
    rw [weight₁₀ he]

theorem three_last (he : 0 < e) (d : ℝ) (hv : b 0 < v) :
    three e d 2 1 v = Real.sqrt e ^ 3 *
      triangleMass (z e d) (-(scaled e v)) (-(scaled e (-2))) := by
  let Z := z e d
  let F := fun x => φ (x-Z)
  let J := fun x => (φ (x-Z))⁻¹
  let K := fun x => φ x ^ 2
  have hk := nested.factors (-2) v (scaleFactor Z) (scaleFactor Z)⁻¹ 1
    (fun x => F (scaled e x)) (fun x => J (scaled e x)) (fun x => K (scaled e x))
  have hs : scaleFactor Z ≠ 0 := Real.exp_ne_zero _
  rw [mul_inv_cancel₀ hs,one_mul,one_mul,nested.scale _ _ (rescale he) F J K] at hk
  have hcut : scaled e (-2) ≤ scaled e v :=
    div_le_div_of_nonneg_right (add_le_add_left (entry_lt hv).le _) (Real.sqrt_nonneg _)
  have cf : Continuous F := cont.comp (continuous_id.sub continuous_const)
  have cj : Continuous J := cf.inv₀ fun x => (pos _).ne'
  have ck : Continuous K := cont.pow 2
  rw [nested.mirror hcut cf cj ck] at hk
  have hf (x : ℝ) : F (-x) = φ (x+Z) := by
    unfold F
    rw [show -x-Z = -(x+Z) by ring,Gaussian.neg]
  simp only [show (fun x => K (-x)) = K by ext; simp [K],show ∀ x, J (-x) = (φ (x+Z))⁻¹ from
    fun x => congrArg Inv.inv (hf x),hf] at hk
  rw [three_nested]
  refine Eq.trans ?_ hk
  congr 1
  · ext x
    rw [weight₂₁ he]
  · ext x
    rw [weight_rev,weight₂₁ he,mul_inv]
  · ext x
    rw [weight₂₀ he,one_mul]

theorem three_bypass (he : 0 < e) (d v : ℝ) :
    three e d 2 0 v = Real.sqrt e ^ 3 * ((Real.sqrt 2)⁻¹^3 *
      ∫ t in Real.sqrt 2 * scaled e (-2)..Real.sqrt 2 * scaled e v,
        back (Real.sqrt 2 * scaled e (-2)) t) := by
  let F := fun x => φ x ^ 2
  let J := fun x => (φ x ^ 2)⁻¹
  have h₁ := nested.scale (-2) v (rescale he) F J F
  have hi (f : ℝ → ℝ) (a b : ℝ) : (∫ x in a..b, f (Real.sqrt 2*x)) =
      (Real.sqrt 2)⁻¹ * ∫ t in Real.sqrt 2*a..Real.sqrt 2*b, f t := by
    rw [intervalIntegral.integral_comp_mul_left f (by positivity : Real.sqrt 2 ≠ 0),smul_eq_mul]
  have h₂ := nested.scale (scaled e (-2)) (scaled e v) hi φ (fun x => (φ x)⁻¹) φ
  have hf (x : ℝ) : φ (Real.sqrt 2*x) = F x := (Gaussian.scaled x).trans (square x).symm
  simp only [hf,show (fun x => (F x)⁻¹) = J by rfl] at h₂
  rw [h₂] at h₁
  have hw : weight e d 2 0 = fun x => F (scaled e x) := funext (weight₂₀ he d)
  have hj : weight e d 0 2 = fun x => J (scaled e x) := by
    ext x
    rw [weight_rev,hw]
  rw [three_nested,hw,hj,h₁]
  simp only [nested,back,ratio,segment_int,div_eq_mul_inv,mul_comm _ (φ _)⁻¹]

end Triple

namespace Gaussian
variable {a b : ℝ}

theorem back_integral (ha : a ≤ 0) (hb : 0 ≤ b) :
    |(∫ t in a..b, back a t)| ≤ history a * N + 4*N*Real.log (1+b) := by
  have hab := ha.trans hb
  have hint : 0 ≤ ∫ t in a..b, back a t :=
    intervalIntegral.integral_nonneg hab fun _ hx => back_nonneg hx.1
  rw [abs_of_nonneg hint]
  have hl : (∫ t in a..0, back a t) ≤ history a * (G 0-G a) := by
    rw [G_sub,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ha ((cback a).intervalIntegrable _ _)
      ((continuous_const.mul cont).intervalIntegrable _ _)
    intro x hx
    change _ ≤ history a * φ x
    rw [mul_comm (history a)]
    exact mul_le_mul_of_nonneg_left (history_bound hx.1 hx.2) (pos x).le
  have hr : (∫ t in (0:ℝ)..b, back a t) ≤
      history a * (G b-G 0) + 4*N*Real.log (1+b) := by
    let F := fun t => history a * G t + 4*N*Real.log (1+t)
    have hf : MonotoneOn (fun t => F t - ∫ s in (0:ℝ)..t, back a s) (Icc 0 b) := by
      apply mono_of_slope
      intro t ht
      have h : 0 < 1+t := by linarith [ht.1]
      have hd := ((G_deriv t).const_mul (history a)).fun_add
        ((((hasDerivAt_id' t).const_add 1).log h.ne').const_mul (4*N))
      refine ⟨_,hd.hasDerivWithinAt.fun_sub (Volterra.primitive (cback a).continuousOn
        (left_mem_Icc.mpr hb) ht),sub_nonneg.mpr ?_⟩
      obtain ⟨h₀,h₁⟩ := back_remainder ha ht.1
      rw [mul_one_div,← sub_le_iff_le_add',le_div_iff₀ h]
      linarith only [h₀,h₁]
    have hh := hf (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
    simp only [F,add_zero,Real.log_one,mul_zero,intervalIntegral.integral_same,sub_zero] at hh
    linarith only [hh]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cback a).intervalIntegrable a 0) ((cback a).intervalIntegrable _ b)]
  linarith only [hl,hr,mul_le_mul_of_nonneg_left (show G b - G a ≤ N from segment_bound a b) (history_nonneg ha)]

end Gaussian
end ReturnLaws
