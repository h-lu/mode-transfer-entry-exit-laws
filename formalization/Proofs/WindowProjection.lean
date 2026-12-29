module

public import Statement
public import Proofs.WindowStable
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Projection of normalized propagation onto the invariant summands -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded

theorem project_flow {g : ℝ → Op k} {μ : ℝ → ℝ} (L : Vec n →L[ℝ] Vec k)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hμ : ContinuousOn μ (Icc a b))
    (hi : ∀ x ∈ Icc a b, ∀ v, L (f x v) = g x (L v))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (η : ℝ) (v : Vec n) :
    L (normEvol f μ η t s v) = normEvol g μ η t s (L v) := by
  have ha := evolves_of_continuous hf η
  have hb := evolves_of_continuous hg η
  let D := fun x => (1/η) • (g x - μ x • (1:Op k))
  have hd : ContinuousOn D (Icc a b) :=
    (continuousOn_const (c := 1/η)).smul (hg.sub (hμ.smul (continuousOn_const (c := (1:Op k)))))
  refine Volterra.unique (Y := fun y => L (normEvol f μ η y s v))
    (W := fun y => normEvol g μ η y s (L v)) hd hs ?_ ?_ ?_ ht
  · simp [normEvol,ha.self hs,hb.self hs]
  · intro x hx
    apply (L.hasFDerivAt.comp_hasDerivWithinAt x ((normEvol_forward ha hμ hx hs).clm_apply
      (hasDerivWithinAt_const x (Icc a b) v))).congr_deriv
    simp only [D,map_zero,add_zero,mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,
      map_smul,map_sub,hi x hx]
  intro x hx
  apply ((normEvol_forward hb hμ hx hs).clm_apply
    (hasDerivWithinAt_const x (Icc a b) (L v))).congr_deriv
  simp only [D,map_zero,add_zero,mul_apply_eq_comp,smul_apply]

def blockFlow (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  normEvol (W.blocks f η) (absc ∘ f) η

def restFlow (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  normEvol (W.rest f η) (absc ∘ f) η

structure Regular (W : Window n) (f : ℝ → Op n) (η : ℝ) : Prop extends W.Interval f η where
  frame : ∀ x ∈ Icc W.a W.b, ContDiffAt ℝ ∞ (W.frame3 f η) x
  inverse : ∀ x ∈ Icc W.a W.b, InversePair (W.frame3 f η x) (W.frame3 f η x).inverse
  actual : ContinuousOn (W.raw f η) (Icc W.a W.b)
  model : ContinuousOn (W.blocks f η) (Icc W.a W.b)
  lower : ContinuousOn (W.rest f η) (Icc W.a W.b)
  diagonal : ∀ x ∈ Icc W.a W.b, blockPart 2 (W.blocks f η x) = W.blocks f η x

theorem Family.regular (h : W.Family F) : ∀ᶠ q in approach, W.Regular (F q.1) q.2 := by
  filter_upwards [h.intervals,h.local_strip,(h.reduction 3).filter_mono approach_le]
    with q hi hm hr
  have hp (x : ℝ) : ContDiffAt ℝ ∞ (fun y => (q,y)) x := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨hi,?_,fun x hx => (hm x hx).inv,?_,?_,?_,fun _ hx => diagonal_blocks hr.1 hx⟩
  · exact fun x hx => (hm x hx).frame.comp x (f := fun y => (q,y)) (hp x)
  · intro x hx
    have hh := (hm x hx).exact_cd.comp x (f := fun y => (q,y)) (hp x)
    simp only [Function.comp_def] at hh
    exact hh.continuousAt.continuousWithinAt
  · intro x hx
    have hh := (hm x hx).model.comp x (f := fun y => (q,y)) (hp x)
    simp only [Function.comp_def] at hh
    exact hh.continuousAt.continuousWithinAt
  exact fun x hx => ((hm x hx).lower.comp x (f := fun y => (q,y)) (hp x)).continuousAt.continuousWithinAt

theorem Regular.split (h : W.Regular f η) (hs : s ∈ Icc W.a W.b)
    (ht : t ∈ Icc W.a W.b) (v : Vec n) :
    W.blockFlow f η t s v =
      fuse n 2 (W.pairFlow f η t s (fstC 2 n v)) (W.restFlow f η t s (sndC 2 n v)) := by
  apply vec_eq (g := 2)
  · rw [fst_fuse h.rank]
    exact project_flow (fstC 2 n) h.model h.matrix h.rate (fun x hx z => by
      rw [fst_block h.rank (h.diagonal x hx),group_blocks]) hs ht η v
  rw [snd_fuse h.rank]
  exact project_flow (sndC 2 n) h.model h.lower h.rate
    (fun x hx => snd_block h.rank (h.diagonal x hx)) hs ht η v

theorem Regular.column (h : W.Regular f η) (hs : s ∈ Icc W.a W.b)
    (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    W.blockFlow f η t s (insertAt n 2 0 v) = insertAt n 2 0 (W.pairFlow f η t s v) := by
  rw [h.split hs ht,fst_insert h.rank,snd_upper h.rank,map_zero,fuse,map_zero,add_zero]

end Window
end ReturnLaws
