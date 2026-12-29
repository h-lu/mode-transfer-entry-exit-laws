module

public import Statement
public import Proofs.SectionJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Composition of uniformly controlled derivatives -/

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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Bound.pair (h : Bound K S f) (a : Bound K S g) :
    Bound K S (fun i x => (f i x,g i x)) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨L,_,hw⟩ := a
  exact ⟨max C L,lt_max_of_lt_left hC,fun i hi x hx =>
    max_le_max (hb i hi x hx) (hw i hi x hx)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ G] in
theorem Bound.map [FiniteDimensional ℝ F] (h : Bound K S f)
    {p : F → G} (hp : Continuous p) : Bound K S (fun i x => p (f i x)) := by
  obtain ⟨C,_,hb⟩ := h
  obtain ⟨L,hw⟩ := (isCompact_closedBall (0:F) C).exists_bound_of_continuousOn hp.continuousOn
  exact ⟨max 1 L,lt_max_of_lt_left one_pos,fun i hi x hx =>
    (hw _ (mem_closedBall_zero_iff.mpr (hb i hi x hx))).trans (le_max_right ..)⟩

theorem Has.pair (h : Has K S f k) (a : Has K S g k) (hf : Smooth K S f)
    (hg : Smooth K S g) (hu : ∀ i ∈ K, UniqueDiffOn ℝ (S i)) :
    Has K S (fun i x => (f i x,g i x)) k := by
  induction k generalizing f g with
  | zero => exact h.val.pair a.val
  | succ k ih =>
    refine ⟨h.val.pair a.val,fun v =>
      (ih (h.2 v) (a.2 v) (hf.part v) (hg.part v)).congr
        ((hf.part v).pair (hg.part v)) ((hf.pair hg).part v) hu ?_⟩
    intro i hi x hx
    have ht := (((hf i hi x hx).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hg i hi x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact DFunLike.congr_fun ht.symm v

theorem Has.map [FiniteDimensional ℝ F] (h : Has K S f k)
    (hf : Smooth K S f) (hu : ∀ i ∈ K, UniqueDiffOn ℝ (S i))
    {p : F → G} (hp : ContDiff ℝ ∞ p) :
    Has K S (fun i x => p (f i x)) k := by
  induction k generalizing F with
  | zero => exact h.val.map hp.continuous
  | succ k ih =>
    let P : F × F → G := fun z => fderiv ℝ p z.1 z.2
    have hP : ContDiff ℝ ∞ P :=
      ((hp.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
    refine ⟨h.val.map hp.continuous, fun v => ?_⟩
    have hh := hf.pair (hf.part v)
    refine (ih (h.down.pair (h.2 v) hf (hf.part v) hu) hh hP).congr (hh.comp hP)
      ((hf.comp hp).part v) hu ?_
    intro i hi x hx
    have ht := (((hp.differentiable (by simp)) (f i x)).hasFDerivAt.comp x
      ((hf i hi x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact DFunLike.congr_fun ht.symm v

theorem All.map [FiniteDimensional ℝ F] (h : All K S f)
    {p : F → G} (hp : ContDiff ℝ ∞ p) : All K S (fun i x => p (f i x)) :=
  ⟨h.domain,h.smooth.comp hp,fun k => (h.jet k).map h.smooth h.domain hp⟩

theorem All.pair (h : All K S f) (a : All K S g) :
    All K S (fun i x => (f i x,g i x)) :=
  ⟨h.domain,h.smooth.pair a.smooth,
    fun k => (h.jet k).pair (a.jet k) h.smooth a.smooth h.domain⟩

theorem All.combine [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : All K S f) (a : All K S g) {p : F → G → L}
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) :
    All K S (fun i x => p (f i x) (g i x)) := (h.pair a).map hp

end SectionJet
end ReturnLaws
