module

public import Statement
public import Proofs.TurningMajorant
public import Proofs.TurningSlope
public import Proofs.TurningComplex
public import Proofs.WindowBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## First variation of the complex action, with the principal upper root -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

def branchValue (A Q : ℝ → ℝ → ℝ) (e t : ℝ) : ℂ := ↑(A e t) + upper (Q e t)

def variation (A Q : ℝ → ℝ → ℝ) (t : ℝ) : ℂ :=
  ↑(deriv (fun e => A e t) 0) + ↑(deriv (fun e => Q e t) 0)/(2*upper (Q 0 t))

def action (A Q : ℝ → ℝ → ℝ) (a b e : ℝ) : ℂ :=
  ∫ t in a..b, branchValue A Q e t

variable {A B : ℝ → ℝ → ℝ}

theorem fixed_cont (ha : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ∀ᶠ e in 𝓝 0, ContinuousOn (A e) (Icc a b) := by
  have hc : ∀ᶠ e in 𝓝 0, ∀ t ∈ Icc a b, ContDiffAt ℝ 0 (Function.uncurry A) (e,t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((ha t ht).of_le (m := 0) (by simp)).eventually (by simp)
  exact hc.mono fun e he t ht => ((he t ht).continuousAt.comp
    (f := fun x => (e,x)) (x := t) (by fun_prop)).continuousWithinAt

theorem fixed_lip (ha : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ e in 𝓝 0, ∀ t ∈ Icc a b,
      |A e t - A 0 t| ≤ K * |e| := by
  filter_upwards [Window.strip_lip ha] with C hc
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hc] with e he t ht
  simpa only [id_eq,Real.norm_eq_abs,sub_zero] using he t ht

theorem variation_at (ha : ContDiffAt ℝ ∞ (Function.uncurry A) (0,t))
    (hb : ContDiffAt ℝ ∞ (Function.uncurry B) (0,t)) (hn : B 0 t ≠ 0) :
    HasDerivAt (fun e => branchValue A B e t) (variation A B t) 0 := by
  have hd (C : ℝ → ℝ → ℝ) (h : ContDiffAt ℝ ∞ (Function.uncurry C) (0,t)) :
      DifferentiableAt ℝ (fun e => C e t) 0 :=
    (h.comp 0 (f := fun e => (e,t)) (by fun_prop)).differentiableAt (by simp)
  exact (hd A ha).hasDerivAt.ofReal_comp.add (upper_deriv (hd B hb).hasDerivAt hn)

theorem action_variation (h : Profile B 0 a b)
    (ha : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry A) (0,t)) :
    IntervalIntegrable (variation A B) volume a b ∧
    HasDerivAt (action A B a b) (∫ t in a..b, variation A B t) 0 := by
  obtain ⟨g,hg,hb⟩ := h.inverse_bound
  obtain ⟨C,h₁,h₂,hC⟩ := ((fixed_lip ha).and
    ((fixed_lip h.smooth).and (eventually_ge_atTop 0))).exists
  have hi : IntervalIntegrable (fun t => C+C*g t) volume a b :=
    intervalIntegrable_const.add (hg.const_mul C)
  apply integral_variation (A := fun t => B 0 t ≠ 0) h.span.le _ hi _
    (fun t ht => variation_at (ha t ht) (h.smooth t ht))
  · filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with e he hf hn t ht hq
    have hp : 0 < |e| := abs_pos.mpr hn
    rw [slope_def_module,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ hp]
    unfold branchValue
    rw [add_sub_add_comm,← Complex.ofReal_sub]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,show |e| *(C+C*g t) = C*|e|+C*|e| *g t by ring]
    exact add_le_add (he t ht) ((upper_lip _ hq).trans
      (mul_le_mul (hf t ht) (hb t ht hq) (by positivity) (by positivity)))
  · filter_upwards [fixed_cont ha,h.continuous] with e he hb'
    exact (Complex.continuous_ofReal.comp_continuousOn he).add (upper_cont.comp_continuousOn hb')
  · filter_upwards [Measure.ae_ne volume (h.L 0),Measure.ae_ne volume (h.R 0)] with t hl hr ht
    rw [h.equation.self_of_nhds t]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr hr)) (h.positive ht).ne'

end Turning
end ReturnLaws
