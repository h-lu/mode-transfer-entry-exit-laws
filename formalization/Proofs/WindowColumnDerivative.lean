module

public import Statement
public import Proofs.WindowComplexColumn

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Ordinary derivatives of the normalized column at a simple point -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Turning
variable {v : ℂ}

def columnRate (W : Window n) (f : ℝ → Op n) (t : ℝ) (v : ℂ) (i : Fin n) : ℂ :=
  evalColumn (deriv (W.liftState f) t) (W.waveNumber f t) i +
    v * ↑(coordinate i (W.liftState f t (axis 1)))

theorem coordinate_rate {J : ℝ → Lift n} (hd : ContDiffAt ℝ ∞ J t) (i : Fin n) (u : Vec 2) :
    HasDerivAt (fun x => (coordinate i (J x u):ℂ)) (coordinate i (deriv J t u):ℂ) t := by
  have hh := (coordinate i).hasFDerivAt.comp_hasDerivAt t
    ((hd.differentiableAt (by simp)).hasDerivAt.clm_apply (hasDerivAt_const t u))
  simp only [map_zero,add_zero] at hh
  exact hh.ofReal_comp

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem wave_deriv (ht : t ∈ Icc W.a W.b) (hn : W.Q f 0 t ≠ 0) :
    HasDerivAt (W.waveNumber f) (deriv (W.waveNumber f) t) t := by
  have hd := ((h.fixed_sites ht).self_of_nhds.potential.differentiableAt (by simp)).hasDerivAt
  exact (upper_deriv hd hn).differentiableAt.hasDerivAt

theorem branch_deriv (ht : t ∈ Icc W.a W.b) (hq : HasDerivAt (W.waveNumber f) v t) :
    HasDerivAt (W.upperBranch f) (deriv (W.upperBranch f) t) t := by
  have hd := ((h.fixed_sites ht).self_of_nhds.trace.differentiableAt (by simp)).hasDerivAt
  exact ((hd.div_const 2).ofReal_comp.fun_add hq).differentiableAt.hasDerivAt

theorem column_deriv (ht : t ∈ Icc W.a W.b) (hq : HasDerivAt (W.waveNumber f) v t)
    (i : Fin n) : HasDerivAt (fun x => W.headColumn f x i) (W.columnRate f t v i) t := by
  have hd := coordinate_rate (h.lift_smooth ht) i
  apply ((hd (axis 0)).fun_add (hq.fun_mul (hd (axis 1)))).congr_deriv
  simp only [columnRate,evalColumn]
  ring

end Family

end Window
end ReturnLaws
