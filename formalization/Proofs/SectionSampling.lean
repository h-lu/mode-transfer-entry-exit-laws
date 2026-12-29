module

public import Statement
public import Proofs.SectionJet
public import Proofs.LayerTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds after evaluation along a stopped curve -/

set_option synthInstance.maxHeartbeats 180000

namespace Layer
variable {ι B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Zone ι} {I : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → B}
    {z : Field ι (ℝ × ℝ)} {j : ℕ}

theorem sample_deriv {ν : ℝ × ℝ → B} {u : ℝ → ℝ × ℝ} {x : ℝ}
    (hv : ContDiffAt ℝ ∞ ν (u x)) (hu : ContDiffAt ℝ ∞ u x) :
    (deriv u x).1 • fderiv ℝ ν (u x) (1,0) +
    (deriv u x).2 • fderiv ℝ ν (u x) (0,1) = deriv (ν ∘ u) x := by
  rw [(((hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (hu.differentiableAt (by simp)).hasDerivAt)).deriv,← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem Jet.sample (hz : Jet S j 0 z) (hf : SectionJet.All S.family I f)
    (hm : ∀ i ∈ S.family, ∀ t ≥ 0, MapsTo (z i t) S.params (I i)) :
    Jet S j 0 (fun i t e => f i (z i t e)) := by
  induction j generalizing f with
  | zero =>
    refine Jet.start (fun _ hi _ ht _ he =>
      (hf.smooth _ hi _ (hm _ hi _ ht he)).comp _ (hz.smooth _ hi _ ht _ he)) ?_
    obtain ⟨C,hC,h⟩ := hf.bound
    exact Bound.rate ⟨C,hC,fun _ hi _ ht _ he => h _ hi _ (hm _ hi _ ht he)⟩
  | succ k ih =>
    have hs : Smooth S (fun i t e => f i (z i t e)) :=
      fun _ hi _ ht _ he => (hf.smooth _ hi _ (hm _ hi _ ht he)).comp _ (hz.smooth _ hi _ ht _ he)
    obtain ⟨C,hC,h⟩ := hf.bound
    have hb : Bound S (fun i t e => f i (z i t e)) :=
      ⟨C,hC,fun _ hi _ ht _ he => h _ hi _ (hm _ hi _ ht he)⟩
    refine Jet.step hs hb.rate ?_
    have hz' := hz.mono (Nat.le_succ k)
    have hp := (hz.diff.project (ContinuousLinearMap.fst ℝ ℝ ℝ)).smul
      (ih hz' (hf.diff (1,0)))
    have hq := (hz.diff.project (ContinuousLinearMap.snd ℝ ℝ ℝ)).smul
      (ih hz' (hf.diff (0,1)))
    rw [zero_add] at hp hq
    exact (hp.add hq).congr (fun _ hi _ ht _ he => sample_deriv
      (hf.smooth _ hi _ (hm _ hi _ ht he)) (hz.smooth _ hi _ ht _ he))
end Layer
end ReturnLaws
