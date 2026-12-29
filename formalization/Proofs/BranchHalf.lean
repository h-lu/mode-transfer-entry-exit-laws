module

public import Statement
public import Proofs.BranchBoundary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Centering one half-line at the maximal diagonal entry -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

structure Peak (d : Fin k → ℝ) (i : Fin k) : Prop where
  zero : d i = 0
  neg : ∀ j, j ≠ i → d j < 0

def line (d : Fin k → ℝ) (t : ℝ) (i : Fin k) := t*d i
def shift (d : Fin k → ℝ) (g : ℂ) (t : ℝ) := selected (line d t) g

theorem line_cont (d : Fin k → ℝ) : Continuous (line d) := by unfold line; fun_prop

theorem shift_cont (hk : 0 < k) (d : Fin k → ℝ) (hg : g ≠ 0) (hu : 0 ≤ g.im) :
    Continuous (shift d g) :=
  continuous_iff_continuousAt.mpr fun _ =>
    boundary hk (line_cont d).continuousAt tendsto_const_nhds hg (Eventually.of_forall fun _ => hu)

theorem shift_cont_slit (hk : 0 < k) (d : Fin k → ℝ) (hg : g ∈ Complex.slitPlane) :
    Continuous (shift d g) :=
  continuous_iff_continuousAt.mpr fun _ =>
    convergence hk (line_cont d).continuousAt tendsto_const_nhds
      (Eventually.of_forall fun _ => top hk _ _) (fun _ hz _ => unique_slit hk hg hz)

namespace Peak
variable (hd : Peak d i)
include hd

theorem nonpos (j : Fin k) : d j ≤ 0 := by
  rcases eq_or_ne j i with h|h
  · exact h ▸ hd.zero.le
  exact (hd.neg j h).le

theorem origin (t : ℝ) : product (line d t) 0 = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [line,hd.zero])

theorem close (ht : 0 ≤ t) (hg : ‖g‖ < r) (hr : 1 ≤ r) :
    ‖shift d g t‖ ≤ 2*r := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  let z := shift d g t
  have hz : Top (line d t) g z := top hk _ _
  obtain ⟨j,hj⟩ := near_diagonal hk hz.root hg hr
  have h₁ : z.re < r := by
    have hle : z.re - t*d j < r := (Complex.re_le_norm (z-line d t j)).trans_lt hj
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (hd.nonpos j)]
  have h₂ : |z.im| < r := by
    simpa using (Complex.abs_im_le_norm (z-line d t j)).trans_lt hj
  obtain ⟨w,hw,hw'⟩ := distance (d := line d t) (z := 0) (g := g) hk
    (zero_lt_one.trans_le hr) (by rw [hd.origin,zero_sub,norm_neg]; exact hg.trans_le (le_self_pow₀ hr hk.ne'))
  rw [zero_sub,norm_neg] at hw'
  have hl := hz.upper w hw
  have h₃ := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw')).1
  have hv : |z.re| ≤ r := abs_le.mpr ⟨by linarith,h₁.le⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
end Peak

end Branch
end ReturnLaws
