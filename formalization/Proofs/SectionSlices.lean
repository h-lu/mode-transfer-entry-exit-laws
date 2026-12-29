module

public import Statement
public import Proofs.SectionLine
public import Proofs.Jets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Vertical jets and the right Taylor coefficients on a rectangular section -/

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

variable {I : ι → Set ℝ} {y : ι → ℝ → F} {W : Set ℝ} {b : ι → ℝ → ℝ → F}

abbrev Rect (I : ι → Set ℝ) (W : Set ℝ) (b : ι → ℝ → ℝ → F) (K : Set ι) :=
  All K (fun i => I i ×ˢ W) (fun i => Function.uncurry (b i))

theorem vertical (h : Rect I W b K) :
    Rect I W (fun i x => deriv (b i x)) K := by
  refine (h.diff (0,1)).congr ?_ h.domain ?_
  · intro i hi z hz
    apply partial_smooth (f := fun w : ℝ × ℝ => b i w.1) (g := Prod.snd) _ contDiffAt_snd
    exact (h.smooth _ hi _ hz).comp (z,z.2)
      (f := fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) (by fun_prop)
  rintro i hi ⟨x,e⟩ hz
  exact (((h.smooth _ hi _ hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt e
    ((hasDerivAt_const e x).prodMk (hasDerivAt_id' e))).deriv.symm

theorem vertical_iter (h : Rect I W b K) (j : ℕ) :
    Rect I W (fun i x => iteratedDeriv j (b i x)) K := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih => simpa only [iteratedDeriv_succ] using vertical ih

theorem level (h : Rect I W b K) (hu : ∀ i ∈ K, UniqueDiffOn ℝ (I i))
    {e : ℝ} (he : e ∈ W) : All K I (fun i x => b i x e) := by
  exact h.pull (σ := id) (a := fun _ x => (x,e)) hu (mapsTo_id K)
    (fun _ _ _ _ => contDiffAt_id.prodMk contDiffAt_const)
    (fun _ _ _ _ => (hasFDerivAt_id _).prodMk (hasFDerivAt_const e _))
    (fun _ _ _ hx => ⟨hx,he⟩)

theorem coefficient [FiniteDimensional ℝ F] (h : Rect I W b K)
    (hu : ∀ i ∈ K, UniqueDiffOn ℝ (I i)) (he : (0:ℝ) ∈ W) (j : ℕ) :
    All K I (fun i x => coeff j (b i x)) := by
  have hh := level (vertical_iter h j) hu he
  have hc : ContDiff ℝ ∞ (fun y : F => (j.factorial:ℝ)⁻¹ • y) :=
    contDiff_const.smul contDiff_id
  refine (hh.map hc).congr (fun i hi x hx => coeff_smooth
    (f := b i) (h.smooth i hi (x,0) ⟨hx,he⟩) j) hu ?_
  intro i hi x hx
  have hd : ContDiffAt ℝ ∞ (b i x) 0 :=
    (h.smooth i hi (x,0) ⟨hx,he⟩).comp 0 (f := fun t => (x,t))
      (contDiffAt_const.prodMk contDiffAt_id)
  change (j.factorial:ℝ)⁻¹ • iteratedDeriv j (b i x) 0 = coeff j (b i x)
  rw [coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
    (hd.of_le (by simp)) self_mem_Ici]

theorem lift (h : All K I y) (hw : UniqueDiffOn ℝ W) :
    Rect I W (fun i x _ => y i x) K := by
  exact h.pull (σ := id) (a := fun _ => Prod.fst)
    (fun _ hi => (h.domain _ hi).prod hw) (mapsTo_id K) (fun _ _ _ _ => contDiffAt_fst)
    (fun _ _ _ _ => hasFDerivAt_fst) (fun _ _ _ hx => hx.1)

end SectionJet
end ReturnLaws
