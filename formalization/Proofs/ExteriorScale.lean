module

public import Statement
public import Proofs.ExteriorLift
public import Proofs.LeaderAffine

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Invariance of the line and its projection under a positive time change -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {v : Vec n} {w : Row n} {g : ℝ → Op n}

theorem leader_scale (ha : Leader A (absc A) 0) (hc : 0 < C) :
    Leader (C • A) (absc (C • A)) 0 := by
  have hh := ha.affine (A := C • A) (b := 0) hc (by simp)
  rw [hh.absc_eq]
  exact hh

theorem unit_scale (ha : Leader A (absc A) 0) (hv : UnitLine A (absc A) v w) (hc : 0 < C) :
    UnitLine (C • A) (absc (C • A)) v w := by
  rw [absc_scale ha.dim _ hc]
  refine ⟨⟨?_,?_,hv.1.2.2⟩,hv.2⟩
  · rw [smul_apply,hv.1.1,smul_smul]
  apply ContinuousLinearMap.ext
  intro x
  have he : w (A x) = absc A • w x := DFunLike.congr_fun hv.1.2.1 x
  rw [ContinuousLinearMap.comp_apply,smul_apply,map_smul,he,smul_apply,smul_smul]

theorem Section.restrict (hp : Section f a b p) (hs : Icc s t ⊆ Icc a b) :
    Section f s t p := ⟨hp.1.mono hs,fun _ hx => hp.2 _ (hs hx)⟩

theorem Section.scale (hp : Section f a b p)
    (hs : ∀ x ∈ Icc a b, ∃ d : ℝ, 0 < d ∧ g x = d • f x) : Section g a b p := by
  refine ⟨hp.1,?_⟩
  intro x hx
  obtain ⟨d,hd,hh⟩ := hs x hx
  obtain ⟨hl,hu⟩ := hp.2 x hx
  rw [hh]
  exact ⟨leader_scale hl hd,unit_scale hl hu hd⟩

theorem Section.unit (hp : Section f a b p) (hx : x ∈ Icc a b) :
    UnitLine (f x) (absc (f x)) (p x).r (p x).l := (hp.2 x hx).2

theorem Section.proj (hp : Section f a b p) (hx : x ∈ Icc a b) :
    projector (f x) = outer (p x).r (p x).l :=
  projector_eq (hp.2 x hx).1 (hp.unit hx)

theorem Section.smooth (hp : Section f a b p) (hx : x ∈ Icc a b) :
    ContDiffAt ℝ ∞ (fun t => (p t).r) x ∧ ContDiffAt ℝ ∞ (fun t => (p t).l) x :=
  ⟨(hp.1.at_point hx).fst,(hp.1.at_point hx).snd⟩

theorem Section.norm (hp : Section f a b p) (hx : x ∈ Icc a b) : ‖(p x).r‖ = 1 :=
  (hp.unit hx).2

theorem Section.test (hp : Section f a b p) (hx : x ∈ Icc a b) :
    (p x).l (p x).r = 1 := (hp.unit hx).1.2.2

end Window
end ReturnLaws
