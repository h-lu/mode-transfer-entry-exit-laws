module

public import Statement
public import Proofs.TurningExpansion
public import Proofs.WindowCost
public import Proofs.WindowLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Complex action on an interval with a fixed matrix family -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Turning

def halfTrace (W : Window n) (f : ℝ → Op n) (η t : ℝ) := W.traceCoeff f η t / 2
def waveNumber (W : Window n) (f : ℝ → Op n) (t : ℝ) := upper (W.Q f 0 t)
def upperBranch (W : Window n) (f : ℝ → Op n) := branchValue (W.halfTrace f) (W.Q f) 0
def firstVariation (W : Window n) (f : ℝ → Op n) := variation (W.halfTrace f) (W.Q f)
def complexAction (W : Window n) (f : ℝ → Op n) := action (W.halfTrace f) (W.Q f) W.a W.b

theorem Cyclic.branch_re (h : W.Cyclic f t) : (W.upperBranch f t).re = absc (f t) := by
  rw [h.rate]
  simp [upperBranch,branchValue,halfTrace,positiveRoot,sqrt_max]

theorem Cyclic.other_root (h : W.Cyclic f t) :
    (cp (f t)).eval (W.upperBranch f t - 2*W.waveNumber f t) = 0 := by
  have hs := h.split
  rw [← hs.2.1.similar _,cp_blocks hs.1 hs.2.2.1,Polynomial.eval_mul]
  apply mul_eq_zero_of_left
  rw [Duo.square,Duo.rad_eq hs,← h.potential_zero,← upper_sq (W.Q f 0 t)]
  unfold upperBranch branchValue halfTrace waveNumber
  rw [Duo.mid,h.trace_zero,M_zero]
  ring

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem half_smooth (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.halfTrace f)) (0,t) := by
  have hd := (h.coefficients ht).self_of_nhds.trace
  have hp := hd.comp ((0:ℝ),t) (f := fun z : ℝ × ℝ => (((0:ℝ),z.1),z.2)) (by fun_prop)
  simpa only [Function.comp_def,Function.uncurry,traceRate,halfTrace] using! hp.div_const 2

theorem fixed_Q (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.Q f)) (0,t) := by
  have hp := (h.potential_smooth ht).self_of_nhds.comp ((0:ℝ),t)
    (f := fun z : ℝ × ℝ => (((0:ℝ),z.1),z.2)) (by fun_prop)
  simpa only [Function.comp_def,Function.uncurry,potential] using! hp

theorem fixed_profile : Nonempty (Profile (W.Q f) 0 W.a W.b) :=
  Turning.profile (l := W.l) (r := W.r) h.turns_zero fun _ ht => h.fixed_Q ht

theorem wave_cont : ContinuousOn (W.waveNumber f) (Icc W.a W.b) := by
  obtain ⟨P⟩ := h.fixed_profile
  exact upper_cont.comp_continuousOn P.continuous.self_of_nhds

theorem branch_cont : ContinuousOn (W.upperBranch f) (Icc W.a W.b) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (fixed_cont (fun _ ht => h.half_smooth ht)).self_of_nhds).add h.wave_cont

theorem variation_integrable : IntervalIntegrable (W.firstVariation f) volume W.a W.b := by
  obtain ⟨P⟩ := h.fixed_profile
  exact (action_variation P (fun _ ht => h.half_smooth ht)).1

theorem expansion : ∃ C > 0, Small fun e => ‖W.complexAction f e - W.complexAction f 0 -
      (∫ t in W.a..W.b, W.firstVariation f t) * (e:ℂ)‖ ≤ C * e^2 := by
  obtain ⟨P⟩ := h.fixed_profile
  exact action_expansion P (fun _ ht => h.half_smooth ht)

end Family

end Window
end ReturnLaws
