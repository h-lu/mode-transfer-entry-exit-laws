module

public import Statement
public import Proofs.BranchScaling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Upper boundary formula for a negative signed coupling -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

namespace Peak
variable (hd : Peak d i)
include hd

theorem continuation_neg (hk : 3 ≤ k) (ha : a < 0) :
    action d a = (a:ℂ) ^ ((2/(k:ℝ):ℝ):ℂ) * action d 1 := by
  let U (t : ℝ) := (a:ℂ) + t*Complex.I
  have ht : Tendsto U (𝓝[>] 0) (𝓝 (a:ℂ)) := by
    have hc : Continuous U := by unfold U; fun_prop
    simpa [U] using (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (U t).im := by
    filter_upwards [self_mem_nhdsWithin] with t h
    simpa [U] using (show 0 < t from h)
  have hu := hp.mono fun t h => h.le
  have hn : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne
  have hl := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (z := a)
    ha rfl).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hu⟩)
  rw [Complex.cpow_def_of_ne_zero hn]
  refine tendsto_nhds_unique_of_eventuallyEq (hd.boundary_limit hk ht hn hu)
    ((hl.mul_const _).cexp.mul_const _) ?_
  filter_upwards [hp] with t h
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inr h.ne')
  rw [hd.continuation hk hs,Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs)]
  rfl

theorem rotate (hk : 3 ≤ k) (ha : a < 0) :
    action d a = Complex.exp (Complex.I * (↑(2*π/(k:ℝ):ℝ))) * action d (Complex.ofReal |a|) := by
  rw [hd.continuation_neg hk ha,action_scale (by omega) d (abs_pos.mpr ha.ne),
    Complex.cpow_ofReal,Complex.arg_ofReal_of_neg ha,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_cpow (abs_nonneg a)]
  rw [mul_comm Complex.I,Complex.exp_ofReal_mul_I,
    show 2*π/(k:ℝ) = π*(2/(k:ℝ)) by ring]
  ring

end Peak

end Branch
end ReturnLaws
