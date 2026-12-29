module

public import Statement
public import Proofs.LayerTail
public import Proofs.Jets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A moving scalar primitive and its parameter derivatives -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ → E} {p : ℝ → E} {s t e : ℝ} {j k : ℕ}
variable {b : ℝ → ℝ → ℝ}


def primitive (f : ℝ → ℝ → E) (e t : ℝ) := ∫ s in (0:ℝ)..t, f e s

theorem primitive_cd (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (primitive f)) := by
  have hh := h.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) (by fun_prop)
  have he : Function.uncurry (primitive f) =
      fun z : ℝ × ℝ => z.2 • ∫ s in (0:ℝ)..1, f z.1 (z.2*s) := by
    funext z
    rw [intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]
    rfl
  rw [he]
  exact contDiff_snd.smul (hh.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))

theorem primitive_first (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    first (primitive f) = primitive (first f) := by
  funext e t
  have hh := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (x₀ := e) (f := f) (a := 0) (b := t) (μ := volume)
    univ_mem ((h.of_le (by simp)).contDiffOn)
  have hc : Continuous (fun s => fderiv ℝ (fun x => f x s) e) := by
    have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => f z.2 z.1) := h.comp (contDiff_snd.prodMk contDiff_fst)
    exact (ContDiff.fderiv (f := fun s x => f x s) (g := fun _ => e)
      (m := ∞) (n := ∞) hg contDiff_const (by simp)).continuous
  unfold first
  rw [show (fun x => primitive f x t) = (fun x => ∫ s in (0:ℝ)..t, f x s) from rfl,
    hh.hasDerivAt.deriv,ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 t)]
  rfl

theorem primitive_variation (h : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    variation j (primitive f) = primitive (variation j f) := by
  induction j generalizing f with
  | zero => rw [variation_zero,variation_zero]
  | succ j ih => rw [variation_step,primitive_first h,ih (first_cd h),variation_step]

variable {ι : Type} {S : Zone ι} {u : Field ι E} {p : Field ι ℝ} {a : ι → ℝ}

def integrate (u : Field ι E) : Field ι E := fun i t e => primitive (timed u i) e t

theorem Jet.integrate (h : Jet S k 0 u)
    (hu : ∀ i ∈ S.family, ContDiff ℝ ∞ (Function.uncurry (timed u i))) :
    Jet S k 0 (Layer.integrate u) := by
  refine ⟨fun i hi t _ e _ => (primitive_cd (hu i hi)).contDiffAt.comp e
    (f := fun e => (e,t)) (by fun_prop),fun j hj τ hτ => ?_⟩
  obtain ⟨C,hC,hh⟩ := h.bound j hj _ (half_pos hτ)
  refine ⟨C/(τ/2),by positivity,fun i hi t ht e he => ?_⟩
  change ‖variation j (primitive (timed u i)) e t‖ ≤ _
  rw [primitive_variation (hu i hi),primitive,Pi.zero_apply,zero_add]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * Real.exp (τ/2*t)) (fun s hs => ?_)).trans
  · rw [sub_zero,abs_of_nonneg ht]
    have ht' : t ≤ (τ/2)⁻¹ * Real.exp (τ/2*t) := by
      rw [le_inv_mul_iff₀ (half_pos hτ)]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    apply (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ C*Real.exp (τ/2*t))).trans
    rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_halves,div_eq_mul_inv C]
  rw [uIoc_of_le ht] at hs
  have hb := hh i hi s hs.1.le e he
  rw [Pi.zero_apply,zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs.2 (half_pos hτ).le)) hC.le)

theorem Jet.exp (h : Jet S k 0 p)
    (ha : ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, p i t e ≤ a i * t) :
    Jet S k a (fun i t e => Real.exp (p i t e)) := by
  have hr : Rate S a (fun i t e => Real.exp (p i t e)) := by
    apply Rate.of_estimate one_pos
    intro i hi t ht e he
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
    exact Real.exp_le_exp.mpr (ha i hi t ht e he)
  induction k with
  | zero => exact Jet.start (fun _ hi _ ht _ he => (h.smooth _ hi _ ht _ he).exp) hr
  | succ k ih =>
    apply Jet.step (fun _ hi _ ht _ he => (h.smooth _ hi _ ht _ he).exp) hr
    have hh := (ih (h.mono (Nat.le_succ k))).smul h.diff
    rw [add_zero] at hh
    exact hh.congr fun _ hi _ ht _ he => (h.smooth.der hi ht he).exp.deriv.symm

def factor (p : Field ι ℝ) (i : ι) (t e : ℝ) := Real.exp (-Layer.integrate p i t e)

theorem Jet.factor (h : Jet S k 0 p)
    (hc : ∀ i ∈ S.family, ContDiff ℝ ∞ (Function.uncurry (timed p i)))
    (ha : ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, -a i ≤ p i t e) :
    Jet S k a (Layer.factor p) := by
  have hn : Jet S k 0 (fun i t e => -Layer.integrate p i t e) :=
    ((Jet.zero S k 0).sub (h.integrate hc)).congr fun _ _ _ _ _ _ => zero_sub _
  apply hn.exp
  intro i hi t ht e he
  have hcont : Continuous (fun s => p i s e) :=
    (hc i hi).continuous.comp (f := fun s => (e,s)) (by fun_prop)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => -a i)
    ht intervalIntegrable_const (hcont.intervalIntegrable _ _) (fun _ hs => ha _ hi _ hs.1 _ he)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_neg,mul_comm] at hh
  exact neg_le.mp hh

end Layer
end ReturnLaws
