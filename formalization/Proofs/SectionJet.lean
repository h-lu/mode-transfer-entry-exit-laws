module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform derivatives along the regular section of a compact family -/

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

/-- Only differentiation in the continuous variables is needed.
No regularity in the label, which includes the orientation, is imposed. -/
def Smooth (K : Set ι) (S : ι → Set E) (f : ι → E → F) :=
  ∀ i ∈ K, ∀ x ∈ S i, ContDiffAt ℝ ∞ (f i) x

def Bound (K : Set ι) (S : ι → Set E) (f : ι → E → F) :=
  ∃ C > 0, ∀ i ∈ K, ∀ x ∈ S i, ‖f i x‖ ≤ C

def part (v : E) (f : ι → E → F) (i : ι) (x : E) := fderiv ℝ (f i) x v

/-- Bounds need only hold separately in each fixed direction. -/
def Has (K : Set ι) (S : ι → Set E) (f : ι → E → F) : ℕ → Prop
  | 0 => Bound K S f
  | k+1 => Bound K S f ∧ ∀ v, Has K S (part v f) k

structure All (K : Set ι) (S : ι → Set E) (f : ι → E → F) : Prop where
  domain : ∀ i ∈ K, UniqueDiffOn ℝ (S i)
  smooth : Smooth K S f
  jet : ∀ k, Has K S f k

theorem Smooth.part (h : Smooth K S f) (v : E) : Smooth K S (SectionJet.part v f) :=
  fun _ hi _ hx => ((h _ hi _ hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Smooth.pair (h : Smooth K S f) (a : Smooth K S g) :
    Smooth K S (fun i x => (f i x,g i x)) :=
  fun _ hi _ hx => (h _ hi _ hx).prodMk (a _ hi _ hx)

theorem Smooth.comp (h : Smooth K S f) {p : F → G} (hp : ContDiff ℝ ∞ p) :
    Smooth K S (fun i x => p (f i x)) :=
  fun _ hi _ hx => hp.contDiffAt.comp _ (h _ hi _ hx)

theorem Has.val (h : Has K S f k) : Bound K S f := by
  cases k
  · exact h
  exact h.1

theorem Has.down (h : Has K S f (k+1)) : Has K S f k := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,fun v => ih (h.2 v)⟩

theorem Has.congr {f' : ι → E → F} (h : Has K S f k) (hf : Smooth K S f)
    (hg : Smooth K S f') (hu : ∀ i ∈ K, UniqueDiffOn ℝ (S i))
    (he : ∀ i ∈ K, EqOn (f i) (f' i) (S i)) : Has K S f' k := by
  induction k generalizing f f' with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.val
    exact ⟨C,hC,fun i hi x hx => by rw [← he i hi hx]; exact hb i hi x hx⟩
  | succ k ih =>
    refine ⟨(ih h.down hf hg he).val,fun v => ih (h.2 v) (hf.part v) (hg.part v) ?_⟩
    intro i hi x hx
    have hh := (((hf i hi x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun y hy => (he i hi hy).symm) (he i hi hx).symm).fderivWithin (hu i hi x hx)
    rw [((hg i hi x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu i hi x hx)] at hh
    exact DFunLike.congr_fun hh.symm v

theorem All.bound (h : All K S f) : Bound K S f := h.jet 0

theorem All.diff (h : All K S f) (v : E) : All K S (part v f) :=
  ⟨h.domain,h.smooth.part v,fun k => (h.jet (k+1)).2 v⟩

theorem All.congr {f' : ι → E → F} (h : All K S f)
    (hg : Smooth K S f') (hu : ∀ i ∈ K, UniqueDiffOn ℝ (S i))
    (he : ∀ i ∈ K, EqOn (f i) (f' i) (S i)) : All K S f' :=
  ⟨hu,hg,fun k => (h.jet k).congr h.smooth hg hu he⟩

end SectionJet
end ReturnLaws
