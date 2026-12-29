module

public import Statement
public import Proofs.ExpRemainder
public import Proofs.OrderedIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Phase in the scaled crossing variable -/

open Complex

theorem interval_re {a b : ℝ} {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re :=
  (reCLM.intervalIntegral_comp_comm hf).symm

namespace Oscillation
variable {D : Oscillation} {u v M c ν x h t : ℝ}

theorem Hyp.re_integral (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hx : x ∈ Icc (-u) v) :
    c*x^2/2 ≤ (∫ s in (0:ℝ)..x, D.g s).re := by
  have h₀ := center hu hv
  have hg := (hd.gap (band hu hv)).1.continuousOn
  have hi := cII hg h₀ hx
  rw [interval_re hi]
  have hl (s t : ℝ) : IntervalIntegrable (fun z => c*z) volume s t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hr := continuous_re.comp_continuousOn hg
  rcases le_total 0 x with hp|hp
  · have h := intervalIntegral.integral_mono_on hp (hl _ _) (cII hr h₀ hx)
      (fun s hs => hd.re_right (Icc_subset_Icc h₀.1 hx.2 hs) hs.1)
    rw [intervalIntegral.integral_const_mul,integral_id] at h
    exact le_trans (by ring_nf; exact le_rfl) h
  · have h := intervalIntegral.integral_mono_on hp (cII hr hx h₀) (hl _ _)
      (fun s hs => hd.re_left (Icc_subset_Icc hx.1 h₀.2 hs) hs.2)
    rw [intervalIntegral.integral_const_mul,integral_id] at h
    rw [intervalIntegral.integral_symm]
    simp only [Function.comp_apply] at h
    linarith

def fullPhase (D : Oscillation) (e x : ℝ) : ℂ :=
  -(∫ t in (0:ℝ)..x, D.g t) / e

def cubic (D : Oscillation) (h t : ℝ) : ℂ :=
  -(iteratedDeriv 2 D.g 0 / 6) * h * (t:ℂ)^3

theorem Hyp.full_re (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) (hh : 0 < h)
    (hx : h*t ∈ Icc (-u) v) :
    (D.fullPhase (h^2) (h*t)).re ≤ -(c/2) * t^2 := by
  rw [fullPhase,div_ofReal_re,neg_re,div_le_iff₀ (by positivity)]
  linarith [hd.re_integral hu hv hx]

theorem Hyp.parabolic_re (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (ξ t : ℝ) :
    (phase (deriv D.g 0) ξ t).re ≤ -(c/2) * t^2 := by
  rw [phase_re]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith [(hd.g_deriv hu hv).1]))
    (sq_nonneg _)


theorem Hyp.exponent_error (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hh : 0 < h) (hx : h*t ∈ Icc (-u) v) :
    let z := D.fullPhase (h^2) (h*t)
    let w := phase (deriv D.g 0) (ν/h) t
    ‖z-w‖ ≤ 2*M*h*|t|^3 ∧ ‖z-w-D.cubic h t‖ ≤ 2*M*h^2*|t|^4 := by
  have he := (hd.gap (band hu hv)).integral_expansion (by positivity)
    (neg_neg_of_pos hu) hv hx
  let T := (∫ s in (0:ℝ)..h*t, D.g s) - D.g 0 * ↑(h*t) - deriv D.g 0 * ↑(h*t)^2/2
  have h₁ : D.fullPhase (h^2) (h*t) - phase (deriv D.g 0) (ν/h) t = -T / (↑h)^2 := by
    unfold fullPhase phase T
    rw [hd.2.1,ofReal_div,ofReal_pow,ofReal_mul]
    have hn : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    field_simp
    ring
  have h₂ : -T / (↑h)^2 - D.cubic h t =
      -(T - iteratedDeriv 2 D.g 0 * ↑(h*t)^3/6) / (↑h)^2 := by
    rw [cubic,ofReal_mul]
    have hn : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    field_simp
    ring
  dsimp only
  rw [h₁,h₂]
  constructor
  · rw [norm_div,norm_neg,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hh,
      div_le_iff₀ (by positivity)]
    apply he.1.trans
    rw [abs_mul,abs_of_pos hh]
    exact le_of_eq (by ring)
  · rw [norm_div,norm_neg,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hh,
      div_le_iff₀ (by positivity)]
    apply he.2.trans
    rw [abs_mul,abs_of_pos hh]
    exact le_of_eq (by ring)

def pathFn (D : Oscillation) (e x : ℝ) := D.H x * exp (D.fullPhase e x)

def leadingFn (D : Oscillation) (h ξ t : ℝ) :=
  (D.H 0 + deriv D.H 0 * ↑(h*t) + D.H 0 * D.cubic h t) * exp (phase (deriv D.g 0) ξ t)

theorem leading_eq (D : Oscillation) (h ξ t : ℝ) :
    D.leadingFn h ξ t = D.H 0 * D.momentFn ξ 0 t + h *
      (deriv D.H 0 * D.momentFn ξ 1 t - D.H 0 * iteratedDeriv 2 D.g 0 / 6 * D.momentFn ξ 3 t) := by
  simp only [leadingFn,cubic,phase,momentFn,ofReal_mul]
  ring


def insideK (u v M t : ℝ) := hErr u v M * |t|^2 +
  (hLip u v M * (2*M) + M*(2*M)) * |t|^4 + M*(2*M)^2 * |t|^6

theorem Hyp.inside_error (hd : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hh : 0 < h) (hx : h*t ∈ Icc (-u) v) :
    ‖D.pathFn (h^2) (h*t) - D.leadingFn h (ν/h) t‖ ≤
      h^2 * (insideK u v M t * bell c t) := by
  have hr := hd.full_re hu hv hh hx
  have hs := hd.parabolic_re hu hv (ν/h) t
  refine (exp_product_error hr hs (D.H (h*t)) (D.H 0) (deriv D.H 0 * ↑(h*t))
    (D.cubic h t)).trans ?_
  have he := hd.exponent_error hu hv hm hh hx
  have h₀ : ‖D.H 0‖ ≤ M := by rw [H_zero]; exact (hd.direct 1 0).bound (center hu hv)
  calc
    _ ≤ (hErr u v M * |h*t|^2 + hLip u v M * |h*t| * (2*M*h*|t|^3) +
        M*((2*M*h*|t|^3)^2 + 2*M*h^2*|t|^4)) * Real.exp (-(c/2)*t^2) := by
      have h₁ := hd.H_taylor hu hv hm hx
      have h₂ := hd.H_lip hu hv hm hx
      have h₃ := hLip_pos hu hv hm
      have h₄ := he.1
      have h₅ := he.2
      gcongr
    _ = _ := by rw [abs_mul,abs_of_pos hh]; unfold insideK bell; ring

end Oscillation
end ReturnLaws

