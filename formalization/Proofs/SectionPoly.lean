module

public import Statement
public import Proofs.SectionSlices
public import Proofs.AdjointSeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Finite polynomial rows and their derivative in the slow variable -/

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

open Adjoint
variable {I : ι → Set ℝ} {W : Set ℝ} {p : ι → ℕ → ℝ → F}

theorem polynomial [FiniteDimensional ℝ F] (hw : UniqueDiffOn ℝ W)
    (hv : Rect I W (fun (_ : ι) (_ : ℝ) e => e) K)
    (hp : ∀ j ≤ k, All K I (fun i => p i j)) :
    Rect I W (fun i => poly (p i) k) K := by
  induction k with
  | zero =>
    rw [show (fun i => poly (p i) 0) = (fun i x (_ : ℝ) => p i 0 x) from
      funext fun i => funext fun x => funext fun e => poly_base (p i) x e]
    exact lift (hp 0 le_rfl) hw
  | succ k ih =>
    have ht := ih (fun _ hj => hp _ (hj.trans (Nat.le_succ _)))
    have hr := (hv.map (contDiff_id.pow (k+1))).pair (lift (hp _ le_rfl) hw)
    have hd : ContDiff ℝ ∞ (fun z : ℝ × F => z.1 • z.2) :=
      contDiff_fst.smul contDiff_snd
    have ha : ContDiff ℝ ∞ (fun z : F × F => z.1 + z.2) :=
      contDiff_fst.add contDiff_snd
    rw [show (fun i => poly (p i) (k+1)) =
        (fun i x e => poly (p i) k x e + e^(k+1) • p i (k+1) x) from
      funext fun i => funext fun x => funext fun e => poly_step (p i) k x e]
    exact (ht.pair (hr.map hd)).map ha

theorem differentiate (hp : ∀ j ≤ k, All K I (fun i => p i j))
    (h : Rect I W (fun i => poly (p i) k) K) :
    Rect I W (fun i => change (p i) k) K := by
  refine (h.diff (1,0)).congr ?_ h.domain ?_
  · rintro i hi ⟨x,e⟩ hz
    exact change_cd (fun j hj => (hp j hj).smooth i hi x hz.1) e
  rintro i hi ⟨x,e⟩ hz
  exact (((h.smooth _ hi _ hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x e))).deriv.symm

end SectionJet
end ReturnLaws
