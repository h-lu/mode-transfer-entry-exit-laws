module

public import Statement
public import Proofs.EntryModes
public import Proofs.EntryIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The incident scalar and exponential convergence after removing the leading growth -/

set_option synthInstance.maxHeartbeats 180000
open Lyapunov
variable {n : ℕ} {A : Op n} {l γ η L M C δ t d r : ℝ} {v : Vec n} {w : Row n}
namespace Layer
variable {f g : ℝ → Vec n} {u : Vec n}


structure Signal (A : Op n) (l : ℝ) (f g : ℝ → Vec n) (u : Vec n) (δ η C : ℝ) : Prop where
  init : f 0 = δ • u
  unit : ‖u‖ = 1
  small : δ ∈ Icc (0:ℝ) 1
  rate : 0 < η
  size : 0 ≤ C
  regular : ContinuousOn g (Ici 0)
  ode : ∀ t ≥ 0, HasDerivAt f (A (f t) - l • f t + g t) t
  error : ∀ t ≥ 0, ‖g t‖ ≤ C*δ^2 * Real.exp (-η*t)

def amplitude (w : Row n) (f : ℝ → Vec n) := limUnder atTop (fun t => w (f t))
def errorSize (η L C : ℝ) := L*C/η
def tailSize (η L M C : ℝ) := response M L (L*C) + errorSize η L C

namespace Signal
variable (h : Signal A l f g u δ η C) (hm : Modes A l v w η L M)
include h hm

theorem row_integral :
    Tendsto (fun t => w (f t)) atTop (𝓝 (amplitude w f)) ∧
    ∀ t ≥ 0, (∫ s in Ici t, w (g s)) = amplitude w f - w (f t) := by
  apply Layer.limit
  · intro t ht
    have hh := w.hasFDerivAt.comp_hasDerivAt t (h.ode t ht)
    rw [map_add,hm.kill,zero_add] at hh
    exact hh
  have hL := (norm_nonneg _).trans hm.row
  apply Layer.integrable (C := L*(C*δ^2)) h.rate
    (w.continuous.comp_continuousOn h.regular)
  intro t ht
  rw [mul_assoc]
  exact (hm.row_bound _).trans (mul_le_mul_of_nonneg_left (h.error _ ht) hL)

theorem scalar (ht : 0 ≤ t) :
    |amplitude w f - w (f t)| ≤ errorSize η L C * δ^2 * Real.exp (-η*t) := by
  rw [← (h.row_integral hm).2 t ht,← Real.norm_eq_abs]
  have hL := (norm_nonneg _).trans hm.row
  apply (Layer.tail (C := L*(C*δ^2)) h.rate (fun s hs => by
    rw [mul_assoc]
    exact (hm.row_bound _).trans (mul_le_mul_of_nonneg_left (h.error _ (ht.trans hs)) hL))).trans
  unfold errorSize
  exact le_of_eq (by ring)

theorem quadratic :
    |amplitude w f - δ * w u| ≤ errorSize η L C * δ^2 := by
  simpa only [h.init,map_smul,smul_eq_mul,mul_zero,Real.exp_zero,mul_one] using
    h.scalar hm (le_refl 0)

theorem complement (ht : 0 ≤ t) :
    ‖transverse v w (f t)‖ ≤ response M L (L*C) * Real.exp (-η*t) := by
  have hL := (norm_nonneg _).trans hm.row
  have hC := h.size
  have h₀ : ‖transverse v w (f 0)‖ ≤ L * Real.exp (-η*0) := by
    rw [mul_zero,Real.exp_zero]
    apply (hm.proj_bound _).trans
    rw [h.init,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.small.1,h.unit,mul_one]
    exact mul_le_mul_of_nonneg_left h.small.2 hL
  apply hm.metric.weighted (A := damp A l v w) (f := fun s => transverse v w (f s))
    ht le_rfl hL (by positivity) h₀
  intro s hs
  have hh := (transverse v w).hasFDerivAt.comp_hasDerivAt s (h.ode s hs.1)
  rw [map_add,hm.projected] at hh
  refine ⟨_,hh,?_⟩
  rw [add_sub_cancel_left]
  apply le_add_of_nonneg_of_le (mul_nonneg (tolerance_pos hm.metric.pos).le (norm_nonneg _))
  rw [mul_assoc]
  apply (hm.proj_bound _).trans
  refine mul_le_mul_of_nonneg_left ((h.error _ hs.1).trans ?_) hL
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC
    (pow_le_one₀ h.small.1 h.small.2)) (Real.exp_pos _).le

theorem tail (ht : 0 ≤ t) :
    ‖f t - amplitude w f • v‖ ≤ tailSize η L M C * Real.exp (-η*t) := by
  have he : f t - amplitude w f • v = transverse v w (f t) + (w (f t) - amplitude w f) • v := by
    rw [transverse_apply,sub_smul,sub_add_sub_cancel]
  rw [he,tailSize,add_mul]
  apply (norm_add_le _ _).trans (add_le_add (h.complement hm ht) ?_)
  rw [norm_smul,hm.line.2,mul_one,Real.norm_eq_abs,abs_sub_comm]
  have h₀ := div_nonneg (mul_nonneg ((norm_nonneg _).trans hm.row) h.size) h.rate.le
  exact (h.scalar hm ht).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₀
    (pow_le_one₀ h.small.1 h.small.2)) (Real.exp_pos _).le)

end Signal

def leading (l : ℝ) (f : ℝ → Vec n) (t : ℝ) := Real.exp (-l*t) • f t

theorem renormalize (h : HasDerivAt f u t) (A : Op n) (l : ℝ) :
    HasDerivAt (leading l f)
      (A (leading l f t) - l • leading l f t + Real.exp (-l*t) • (u - A (f t))) t := by
  have hh := (((hasDerivAt_id' t).const_mul (-l)).exp.smul h)
  rw [mul_one,mul_comm (Real.exp _),← smul_smul,neg_smul] at hh
  change HasDerivAt (leading l f) (Real.exp (-l*t) • u + -(l • leading l f t)) t at hh
  convert hh using 1
  rw [smul_sub,show A (leading l f t) = Real.exp (-l*t) • A (f t) from map_smul _ _ _]
  abel

end Layer
end ReturnLaws
