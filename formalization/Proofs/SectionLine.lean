module

public import Statement
public import Proofs.SectionPull

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Derivatives and Taylor bounds on one-dimensional slices -/

set_option synthInstance.maxHeartbeats 180000
namespace SectionJet
open Metric
variable {ι κ E F G L : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {K : Set ι} {S : ι → Set E} {f : ι → E → F} {g : ι → E → G}
  {k : ℕ}

variable {I : ι → Set ℝ} {y : ι → ℝ → F}

theorem All.line (h : All K I y) : All K I (fun i => deriv (y i)) := h.diff 1

theorem All.iter (h : All K I y) (j : ℕ) : All K I (fun i => iteratedDeriv j (y i)) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.line

theorem Has.of_derivatives [FiniteDimensional ℝ F]
    (hu : ∀ i ∈ K, UniqueDiffOn ℝ (I i)) (hy : Smooth K I y)
    (hb : ∀ j, Bound K I (fun i => iteratedDeriv j (y i))) (k : ℕ) :
    Has K I y k := by
  induction k generalizing y with
  | zero => simpa only [iteratedDeriv_zero,Has] using hb 0
  | succ k ih =>
    refine ⟨by simpa only [iteratedDeriv_zero] using hb 0,fun v => ?_⟩
    have hd : Smooth K I (fun i => deriv (y i)) := hy.part 1
    have hh := ih hd (fun j => by simpa only [iteratedDeriv_succ'] using hb (j+1))
    have hc : ContDiff ℝ ∞ (fun z : F => v • z) := contDiff_const.smul contDiff_id
    refine (hh.map hd hu hc).congr (hd.comp hc) (hy.part v) hu ?_
    intro i hi x hx
    change v • fderiv ℝ (y i) x 1 = fderiv ℝ (y i) x v
    rw [← map_smul,smul_eq_mul,mul_one]

theorem All.of_derivatives [FiniteDimensional ℝ F] (hu : ∀ i ∈ K, UniqueDiffOn ℝ (I i))
    (hy : Smooth K I y) (hb : ∀ j, Bound K I (fun i => iteratedDeriv j (y i))) :
    All K I y := ⟨hu,hy,Has.of_derivatives hu hy hb⟩

end SectionJet
end ReturnLaws
