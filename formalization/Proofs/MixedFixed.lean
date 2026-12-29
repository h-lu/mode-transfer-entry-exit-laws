module

public import Statement
public import Proofs.MixedScalar
public import Proofs.PhysicalControl
public import Proofs.PhysicalCut

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A continuous signed amplitude with the unperturbed entry action removed -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

def fixedAmp (P : Passage n d 1) (δ χ e : ℝ) :=
  Real.exp (-P.S P.u/e) * P.rawAmp δ χ e

theorem fixed_cont (he : 0 < e) (hc : ContinuousAt (P.rawAmp δ χ) e) :
    ContinuousAt (P.fixedAmp δ χ) e :=
  (show ContinuousAt (fun t => Real.exp (-P.S P.u/t)) e by
    fun_prop (disch := exact he.ne')).mul hc

theorem fixed_eq (P : Passage n d 1) (δ χ e : ℝ) :
    P.fixedAmp δ χ e = P.amp δ e χ * Real.exp ((P.action e P.u - P.S P.u)/e) := by
  rw [fixedAmp,amp_raw,mul_right_comm,← Real.exp_add]
  congr 2
  ring

theorem fixed_sgn (P : Passage n d 1) (δ χ e : ℝ) :
    sgn (P.fixedAmp δ χ e) = sgn (P.amp δ e χ) := by
  rw [fixed_eq,sgn_pos_factor (Real.exp_pos _)]

theorem fixed_zero (P : Passage n d 1) (δ χ e : ℝ) :
    P.fixedAmp δ χ e = 0 ↔ P.amp δ e χ = 0 := by
  rw [fixed_eq,mul_eq_zero,or_iff_left (Real.exp_pos _).ne']

theorem fixed_cost (he : 0 < e) (ha : P.amp δ e χ ≠ 0) :
    costReal e (P.fixedAmp δ χ e) = costReal e (P.amp δ e χ) - (P.action e P.u - P.S P.u) := by
  rw [fixed_eq,costReal,costReal,abs_mul,abs_of_pos (Real.exp_pos _),
    Real.log_mul (abs_ne_zero.mpr ha) (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring

theorem Rate.fixed_cost_at (hv : P.Rate e η) (hp : P.Admissible γ) (he : 0 < e)
    (ha : P.amp δ e χ ≠ 0) (ht : t ∈ Icc P.u P.v) :
    costReal e (P.amp δ e χ) - P.action e t = costReal e (P.fixedAmp δ χ e) - P.S t := by
  rw [fixed_cost he ha,hv.one_cut hp.entry ht,hv.one_cut hp.entry hp.u_mem]
  ring

end Passage
end ReturnLaws
