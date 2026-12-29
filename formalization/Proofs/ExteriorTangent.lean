module

public import Statement
public import Proofs.ExteriorScale
public import Proofs.StableBox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A local choice controls derivatives for either smooth orientation -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def right (p : ℝ → Line n) := fun x => (p x).r
def left (p : ℝ → Line n) := fun x => (p x).l

theorem Section.deriv_pair (hp : Section f a b p) (ht : t ∈ Icc a b) :
    deriv (pair p) t = (deriv (right p) t,deriv (left p) t) :=
  (((hp.smooth ht).1.differentiableAt (by simp)).hasDerivAt.prodMk
    ((hp.smooth ht).2.differentiableAt (by simp)).hasDerivAt).deriv

theorem same_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : ℝ → E} (hab : a < b) (ht : t ∈ Icc a b) (hd : DifferentiableAt ℝ g t)
    (he : DifferentiableAt ℝ h t) (hv : g =ᶠ[𝓝[Icc a b] t] h) :
    deriv g t = deriv h t := by
  have hu := uniqueDiffOn_Icc hab t ht
  rw [← hd.derivWithin hu,← he.derivWithin hu,hv.derivWithin_eq (hv.eq_of_nhdsWithin ht)]

theorem Section.align (hp : Section f a b p) (hf : ContinuousAt f t) {φ : Test n}
    (ht : t ∈ Icc a b) (hg : Good φ (f t) 0) :
    pair p =ᶠ[𝓝[Icc a b] t] (choose φ ∘ f) ∨
    pair p =ᶠ[𝓝[Icc a b] t] -(choose φ ∘ f) := by
  have hc : ContinuousAt (fun x => φ (pair p x)) t :=
    φ.continuous.continuousAt.comp (hp.1.at_point ht).continuousAt
  have he := (hf.eventually (tested_near hg)).filter_mono
    (nhdsWithin_le_nhds (s := Icc a b))
  have hu (y) (hy : y ∈ Icc a b) (h : Good φ (f y) 0) :
      pair p y = choose φ (f y) ∨ pair p y = -choose φ (f y) :=
    h.selected.1.alternatives h.1 (hp.unit hy)
  rcases hu _ ht hg with h|h
  · left
    have hq : 0 < φ (pair p t) := by rw [h]; exact hg.selected.2
    filter_upwards [self_mem_nhdsWithin,he,
      (hc.eventually (lt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds] with y hy hh hs
    exact hh.selected.unique hh.1 ⟨hp.unit hy,hs⟩
  right
  have hq : φ (pair p t) < 0 := by rw [h,map_neg]; exact neg_neg_of_pos hg.selected.2
  filter_upwards [self_mem_nhdsWithin,he,
    (hc.eventually (gt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds] with y hy hh hs
  exact (hu y hy hh).resolve_left fun e => hs.not_ge (by rw [e]; exact hh.selected.2.le)

theorem Section.bounds (hp : Section f a b p) (hab : a < b) (hf : ContinuousAt f t)
    {φ : Test n} (ht : t ∈ Icc a b) (hg : Good φ (f t) 0)
    (hc : ‖choose φ (f t)‖ ≤ K) (hd : DifferentiableAt ℝ (choose φ ∘ f) t)
    (he : ‖deriv (choose φ ∘ f) t‖ ≤ M) :
    ‖(p t).l‖ ≤ K ∧ ‖deriv (right p) t‖ ≤ M ∧ ‖deriv (left p) t‖ ≤ M := by
  have hd' := (hp.1.at_point ht).differentiableAt (by simp)
  have hu : ‖pair p t‖ ≤ K ∧ ‖deriv (pair p) t‖ ≤ M := by
    rcases hp.align hf ht hg with hv|hv
    · rw [hv.eq_of_nhdsWithin ht,same_deriv hab ht hd' hd hv]
      exact ⟨hc,he⟩
    rw [hv.eq_of_nhdsWithin ht,same_deriv hab ht hd' hd.neg hv,Pi.neg_apply,norm_neg,
      deriv.neg,norm_neg]
    exact ⟨hc,he⟩
  rw [hp.deriv_pair ht,Prod.norm_def,Prod.norm_def] at hu
  exact ⟨(le_max_right _ _).trans hu.1,max_le_iff.mp hu.2⟩

end Window
end ReturnLaws
