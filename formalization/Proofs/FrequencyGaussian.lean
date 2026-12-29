module

public import Statement
public import Proofs.Gaussian
public import Proofs.ComplexTaylor
public import Proofs.Moments
public import Proofs.FrequencyDomain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Gaussian
open ReturnLaws.Oscillation (mass bell bell_integrable)

theorem gaussian_one : (∫ t, φ t * t) = 0 := by
  have h := integral_neg_eq_self (fun t => φ t * t) volume
  simp only [φ,neg_sq,mul_neg,integral_neg] at h
  unfold φ
  linarith

theorem affine_integral (a b : ℂ) : 
    Integrable (fun t : ℝ => (φ t:ℂ) * (a + b*t)) ∧
    (∫ t : ℝ, (φ t:ℂ) * (a + b*t)) = N * a := by
  have hi : Integrable (fun t => φ t * t) := by
    refine (bell_integrable (c := 1) (by norm_num) 1).mono'
      (cont.mul continuous_id').aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pos t),pow_one,mul_comm,gaussian]
    exact le_rfl
  have h₀ : Integrable (fun t => (φ t:ℂ)*a) := Gaussian.integrable.ofReal.mul_const a
  have h₁ : Integrable (fun t => ((φ t * t : ℝ):ℂ)*b) := hi.ofReal.mul_const b
  have eq (t : ℝ) : (φ t:ℂ) * (a + b*t) = (φ t:ℂ)*a + ((φ t * t : ℝ):ℂ)*b := by
    rw [ofReal_mul]; ring
  simp_rw [eq]
  refine ⟨h₀.add h₁,?_⟩
  rw [integral_add h₀ h₁,integral_mul_const,integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal,Gaussian.integral,gaussian_one]
  simp

theorem saddle_integral {c : ℝ → ℂ} {b : ℂ} {h : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hc : ContinuousOn c (Icc (-4) 1)) (ha : ‖c 0‖ ≤ M) (hb : ‖b‖ ≤ M)
    (he : ∀ t ∈ Icc (-4:ℝ) 1, ‖c t - c 0 - b*t‖ ≤ M*|t|^2) :
    ‖(∫ t in (-4:ℝ)..1, (φ (t/h):ℂ)*c t) - (h:ℂ)*N*c 0‖ ≤
      2*M*mass 1 2*h^3 := by
  let F (t : ℝ) := (φ t:ℂ) * c (h*t)
  let S := Ioc (-4/h) (1/h)
  have hI : -4/h ≤ 1/h := div_le_div_of_nonneg_right (by norm_num) hh.le
  have hS (t) : t ∈ S ↔ h*t ∈ Ioc (-4:ℝ) 1 := by
    simp only [S,mem_Ioc,div_lt_iff₀ hh,le_div_iff₀ hh,mul_comm t h]
  have hF : Integrable (S.indicator F) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
    unfold F
    exact (continuous_ofReal.comp cont).continuousOn.mul
      (hc.comp (continuous_const.mul continuous_id').continuousOn fun t ht =>
        ⟨by simpa [mul_comm t h] using (div_le_iff₀ hh).mp ht.1,
         by simpa [mul_comm t h] using (le_div_iff₀ hh).mp ht.2⟩)
  have heq : (∫ t in (-4:ℝ)..1, (φ (t/h):ℂ)*c t) =
      (h:ℂ) * (∫ t, S.indicator F t) := by
    rw [integral_indicator measurableSet_Ioc]
    change _ = (h:ℂ) * (∫ t in Ioc (-4/h) (1/h), F t)
    rw [← intervalIntegral.integral_of_le hI,← real_smul,← intervalIntegral.integral_comp_div F hh.ne']
    simp [F,mul_div_cancel₀ _ hh.ne']
  let G (t : ℝ) := (φ t:ℂ) * (c 0 + (b*h)*t)
  have hg := affine_integral (c 0) (b*h)
  rw [heq,mul_assoc,← hg.2,← mul_sub,← integral_sub hF hg.1,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos hh]
  have hm := (bell_integrable (c := 1) (by norm_num) 2).const_mul (2*M*h^2)
  suffices aux : ∀ t, ‖S.indicator F t - G t‖ ≤ 2*M*h^2*(|t|^2*bell 1 t) by
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hm
      (Eventually.of_forall aux)) hh.le).trans
    rw [integral_const_mul]
    unfold mass
    exact le_of_eq (by ring)
  intro t
  let d : ℂ := if h*t ∈ Ioc (-4:ℝ) 1 then c (h*t) else 0
  have eq : S.indicator F t - G t = (φ t:ℂ) * (d - c 0 - b*(h*t:ℝ)) := by
    simp only [indicator, F,G,hS,d,ofReal_mul]
    split <;> ring
  rw [eq,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (pos _)]
  have aux : ‖d - c 0 - b*(h*t:ℝ)‖ ≤ 2*M*|h*t|^2 := by
    unfold d
    split
    next ht =>
      exact (he _ (Ioc_subset_Icc_self ht)).trans (by nlinarith [mul_nonneg hM (sq_nonneg |h*t|)])
    next ht =>
      have hn : 1 ≤ |h*t| := by
        by_contra! h'
        have hab := abs_lt.mp h'
        exact ht ⟨by linarith,hab.2.le⟩
      rw [zero_sub]
      apply (norm_sub_le _ _).trans
      rw [norm_neg,norm_mul,norm_real,Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (h*t)),
        mul_nonneg hM (show 0 ≤ 2*|h*t|^2-|h*t|-1 by nlinarith)]
  apply (mul_le_mul_of_nonneg_left aux (pos t).le).trans
  rw [abs_mul,abs_of_pos hh,gaussian]
  unfold bell
  exact le_of_eq (by ring)

theorem JetBound.horizontal (h : D.JetBound M) (hv : ν ∈ band) (he : 0 < e) :
    ‖(∫ t in (-4:ℝ)..1, (φ (t/Real.sqrt e):ℂ)*D.C (I*ν+t)) - D.P₁ e ν‖ ≤
      2*M*mass 1 2*(Real.sqrt e)^3 := by
  obtain ⟨U,ho,hs,_,hc⟩ := h.1
  have ht (t) (h' : t ∈ Icc (-4:ℝ) 1) := zone_horizontal hv (x := t)
    ⟨h'.1,by linarith [h'.2]⟩
  have h₀ : (0:ℝ) ∈ Icc (-4:ℝ) 1 := by constructor <;> norm_num
  have hd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (t) (ht' : t ∈ Icc (-4:ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => f (I*ν+t)) (deriv f (I*ν+t)) (Icc (-4) 1) t := by
    have ha := (hf.differentiableAt (ho.mem_nhds (hs (ht t ht')))).hasDerivAt
    simpa only [mul_one,ofReal_one,Function.comp_def] using
      (ha.comp t ((hasDerivAt_id' t).ofReal_comp.const_add (I*ν))).hasDerivWithinAt
  have hM : 0 ≤ M := le_trans zero_le_one h.2.1
  have hC := h.2.2 _ (ht 0 h₀)
  have eq : D.P₁ e ν = (Real.sqrt e:ℂ)*N*D.C (I*ν+(0:ℝ)) := by
    simp [P₁,N,Real.sqrt_mul' _ he.le,mul_comm (Real.sqrt e:ℂ)]
  rw [eq]
  refine saddle_integral (Real.sqrt_pos.mpr he) hM
    (fun _ hx => (hd hc _ hx).continuousWithinAt) hC.2.1 hC.2.2.2.1 (fun t ht' =>
      complex_linear_error hM h₀ ht' (hd hc) ?_)
  intro u hu
  simpa using derive_power_bound (j := 0) hM h₀ hu (hd (hc.deriv ho))
    (fun s ht' => by simpa using (h.2.2 _ (ht s ht')).2.2.2.2)

end Oscillator
end ReturnLaws
