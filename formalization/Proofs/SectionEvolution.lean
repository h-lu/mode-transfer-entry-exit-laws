module

public import Statement
public import Proofs.SectionLine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform derivatives along a smooth differential equation -/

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

variable {I : ι → Set ℝ} {y : ι → ℝ → F} {z : ι → ℝ → G}

theorem All.ode [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : All K I z) (hy : Smooth K I y) (hb : Bound K I y)
    {p : G → F → F} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (he : ∀ i ∈ K, ∀ x ∈ I i, p (z i x) (y i x) = deriv (y i) x) :
    All K I y := by
  refine ⟨h.domain,hy,?_⟩
  intro k
  induction k with
  | zero => exact hb
  | succ k ih =>
    refine ⟨hb,fun v => ?_⟩
    have hc := h.smooth.pair hy
    have hw : ContDiff ℝ ∞ (fun t => v • Function.uncurry p t) := contDiff_const.smul hp
    refine (((h.jet k).pair ih h.smooth hy h.domain).map hc h.domain hw).congr
      (hc.comp hw) (hy.part v) h.domain ?_
    intro i hi x hx
    change v • p (z i x) (y i x) = _
    rw [he i hi x hx]
    change v • fderiv ℝ (y i) x 1 = fderiv ℝ (y i) x v
    rw [← map_smul,smul_eq_mul,mul_one]

theorem All.restrict {T : ι → Set E} (h : All K S f)
    (hu : ∀ i ∈ K, UniqueDiffOn ℝ (T i)) (ht : ∀ i ∈ K, T i ⊆ S i) :
    All K T f :=
  h.pull (σ := id) (a := fun _ => id) hu (mapsTo_id K)
    (fun _ _ _ _ => contDiffAt_id) (fun _ _ _ _ => hasFDerivAt_id _)
    (fun i hi _ hx => ht i hi hx)

end SectionJet
end ReturnLaws
