module

public import Statement
public import Proofs.DuoNormalize

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth current frames on the neighborhood of a limiting pair -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
open scoped Real
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

structure Family (W : Window n) (F : ℝ → ℝ → Op n) : Prop where
  smooth : ∀ t ∈ Icc W.a W.b, ∀ᶠ q in 𝓝 ((0:ℝ),t), ContDiffAt ℝ ∞ (Function.uncurry F) q
  hyp : W.Hyp (F 0)

structure Cyclic (W : Window n) (f : ℝ → Op n) (t : ℝ) : Prop where
  split : SplitPair (f t) (W.basis f t)
  rows : W.cyclic (f t) (W.basis f t) t = 1

namespace Family
variable (h : W.Family F)
include h

theorem span : W.a < W.b :=
  h.hyp.1.1.trans (h.hyp.1.2.1.trans h.hyp.1.2.2.1)

theorem reference (ht : t ∈ Icc W.a W.b) : SplitPair (F 0 t) (W.T t) := (h.hyp.2.2.2 t ht).1

theorem test_ref (ht : t ∈ Icc W.a W.b) :
    InversePair (test (F 0 t) (W.p t) (W.T t)) (test (F 0 t) (W.p t) (W.T t)).inverse :=
  (h.hyp.2.2.2 t ht).2

theorem smooth_ref (ht : t ∈ Icc W.a W.b) : ∀ᶠ q in 𝓝 ((0:ℝ),t),
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W.T p.2) q ∧
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W.p p.2) q := by
  filter_upwards [continuousAt_snd.eventually (h.hyp.2.2.1.eventually ht),
    continuousAt_snd.eventually (h.hyp.2.1.eventually ht)] with q ht hp
  exact ⟨ht.comp q contDiffAt_snd,hp.comp q contDiffAt_snd⟩

theorem projecting (ht : t ∈ Icc W.a W.b) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t),
    let R := W.projected (F q.1) q.2
    SplitPair (F q.1 q.2) R ∧
    InversePair (test (F q.1 q.2) (W.p q.2) R) (test (F q.1 q.2) (W.p q.2) R).inverse ∧
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W.projected (F p.1) p.2) q := by
  let A := Function.uncurry F
  let R := fun p : ℝ × ℝ => W.projected (F p.1) p.2
  let L := fun p : ℝ × ℝ => W.p p.2
  let u := ((0:ℝ),t)
  have hs := h.reference ht
  have hc := (h.smooth t ht).self_of_nhds
  have hd := (h.smooth_ref ht).self_of_nhds
  have he : R u = W.T t := onto_eq hs
  have hr : ContDiffAt ℝ ∞ R u := cd_onto hs hc hd.1
  have hi : (R u).IsInvertible := by rw [he]; exact inversePair_iff.mp hs.2.1
  have hj : (test (A u) (L u) (R u)).IsInvertible := by
    rw [he]; exact inversePair_iff.mp (h.test_ref ht)
  obtain ⟨S,_,_,hq⟩ := local_split hs
  filter_upwards [h.smooth t ht,h.smooth_ref ht,hc.continuousAt.eventually hq,
    hr.continuousAt.eventually hi.eventually_nhds,
    (cd_test hc hd.2 hr).continuousAt.eventually hj.eventually_nhds] with q hf hl hu hv hw
  exact ⟨of_aligned hu (inversePair_iff.mpr hv) (onto_aligned hu _),
    inversePair_iff.mpr hw,cd_onto hu hf hl.1⟩

theorem frame (ht : t ∈ Icc W.a W.b) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t),
    Cyclic W (F q.1) q.2 ∧ ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W.basis (F p.1) p.2) q := by
  filter_upwards [h.smooth t ht,h.smooth_ref ht,h.projecting ht] with q hf hl hu
  have hx := normalized hu.1 hu.2.1
  exact ⟨⟨hx.1,hx.2⟩,cd_normalize hu.2.1 hf hu.2.2 hl.2⟩

end Family

end Window
end ReturnLaws
