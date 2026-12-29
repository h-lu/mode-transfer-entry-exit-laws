module

public import Statement
public import Proofs.VectorTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform vector field bounds on a compact shooting tube -/

set_option synthInstance.maxHeartbeats 160000
namespace Feedback
variable {s j p i : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

def nonlin (D : Feedback s) (x e : ℝ) (y : Vec s) := D.N x y e

def current (D : Feedback s) (x e : ℝ) := fderiv ℝ (D.nonlin x e)

def region (s : ℕ) (a b r : ℝ) :=
  Icc a b ×ˢ Metric.closedBall (0:Vec s) r ×ˢ Icc 0 r

def smoothN (D : Feedback s) (a b r : ℝ) :=
  SmoothNear (fun z : ℝ × Vec s × ℝ => D.N z.1 z.2.1 z.2.2) (region s a b r)

structure Bounds (D : Feedback s) (p : ℕ) (a b r K : ℝ) : Prop where
  pos : 0 < r
  large : 1 ≤ K
  smooth : D.smoothN a b r
  data : ∀ x ∈ Icc a b, ∀ e ∈ Icc 0 r, VectorTaylor.Data (p+1) (D.nonlin x e) r K

theorem Vanishes.mono (h : D.Vanishes p a b) {u v : ℝ} (hs : Icc u v ⊆ Icc a b) :
    D.Vanishes p u v := by
  obtain ⟨hc,r,hr,hd⟩ := h
  exact ⟨hc.mono (fun _ hx => ⟨hs hx.1,hx.2⟩),r,hr,fun _ hx => hd _ (hs hx)⟩

theorem Vanishes.tube (h : D.Vanishes p a b) : ∃ r > 0, D.smoothN a b r := by
  obtain ⟨U,hU,hs,hc⟩ := h.1
  obtain ⟨V,W,_,hW,hV,hw,hsub⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton.prod isCompact_singleton) hU hs
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hW.mem_nhds (hw (show (0:Vec s × ℝ) ∈ {0} ×ˢ {0} from ⟨rfl,rfl⟩)))
  refine ⟨r,hr,U,hU,?_,hc⟩
  rintro ⟨x,y,e⟩ ⟨hx,hy,he⟩
  refine hsub ⟨hV hx,hr' ?_⟩
  change (y,e) ∈ Metric.closedBall (0:Vec s × ℝ) r
  rw [Metric.mem_closedBall,dist_zero_right,norm_prod_le_iff]
  exact ⟨by simpa using hy,by simpa [abs_of_nonneg he.1] using he.2⟩

theorem partialN (h : ContDiffAt ℝ ∞
    (fun z : ℝ × Vec s × ℝ => D.N z.1 z.2.1 z.2.2) (x,y,e)) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Vec s × ℝ =>
      iteratedFDeriv ℝ i (D.nonlin z.1 z.2.2) z.2.1) (x,y,e) := by
  let g := fun p : ℝ × ℝ => D.nonlin p.1 p.2
  have hh : ContDiffAt ℝ ∞ (Function.uncurry g) ((x,e),y) :=
    ContDiffAt.comp (g := fun z : ℝ × Vec s × ℝ => D.N z.1 z.2.1 z.2.2)
      (f := fun z : (ℝ × ℝ) × Vec s => (z.1.1,z.2,z.1.2)) ((x,e),y) h (by fun_prop)
  exact ContDiffAt.comp (g := fun z : (ℝ × ℝ) × Vec s =>
      iteratedFDeriv ℝ i (g z.1) z.2)
    (f := fun z : ℝ × Vec s × ℝ => ((z.1,z.2.2),z.2.1)) (x,y,e)
      (VectorTaylor.partial_cd hh i) (by fun_prop)


theorem Vanishes.bounds (h : D.Vanishes p a b) :
    ∃ r K, D.Bounds p a b r K := by
  obtain ⟨r₁,h₁,hs⟩ := h.tube
  obtain ⟨r₂,h₂,hv⟩ := h.2
  let r := min r₁ r₂
  have hr := lt_min h₁ h₂
  have hr₁ : r ≤ r₁ := min_le_left _ _
  have hr₂ : r ≤ r₂ := min_le_right _ _
  have hd : D.smoothN a b r := SmoothNear.mono hs (by
    rintro ⟨x,y,e⟩ ⟨hx,hy,he⟩
    exact ⟨hx,Metric.closedBall_subset_closedBall hr₁ hy,he.1,he.2.trans hr₁⟩)
  have hc : IsCompact (region s a b r) := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hi (i : Fin (p+3)) : ∃ M, ∀ z ∈ region s a b r,
      ‖iteratedFDeriv ℝ (i:ℕ) (D.nonlin z.1 z.2.2) z.2.1‖ ≤ M := by
    apply hc.exists_bound_of_continuousOn (f := fun z =>
      iteratedFDeriv ℝ (i:ℕ) (D.nonlin z.1 z.2.2) z.2.1)
    rintro ⟨x,y,e⟩ hz
    exact (partialN (D := D) (SmoothNear.at_point hd hz) i).continuousAt.continuousWithinAt
  choose M hm using hi
  obtain ⟨K,hK⟩ := (finite_range M).bddAbove
  refine ⟨r,max 1 K,hr,le_max_left _ _,hd,?_⟩
  intro x hx e he
  have ht (y) (hy : ‖y‖ ≤ r) : (x,y,e) ∈ region s a b r :=
    ⟨hx,by simpa using hy,he⟩
  refine ⟨hr,le_max_left _ _,?_,fun i hi => hv x hx e ⟨he.1,he.2.trans hr₂⟩ i (by omega),?_⟩
  · intro y hy
    exact ContDiffAt.comp (g := fun z : ℝ × Vec s × ℝ => D.N z.1 z.2.1 z.2.2)
      (f := fun v => (x,v,e)) y (SmoothNear.at_point hd (ht _ hy)) (by fun_prop)
  intro i hi y hy
  exact (hm ⟨i,by omega⟩ _ (ht y hy)).trans ((hK (mem_range_self _)).trans
    (le_max_right _ _))

theorem Bounds.field (h : D.Bounds p a b r K) (he : e ∈ Icc 0 r)
    (ha : SmoothNear (D.P.A e) (Icc a b)) :
    SmoothNear (fun z : ℝ × Vec s => D.field z.1 z.2 e)
      (Icc a b ×ˢ Metric.closedBall (0 : Vec s) r) := by
  apply SmoothNear.of_eventually
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have h₁ : ContinuousAt (fun z : ℝ × Vec s => (z.1,z.2,e)) (x,y) := by fun_prop
  filter_upwards [continuousAt_fst.eventually (ha.eventually hx),
    h₁.eventually (SmoothNear.eventually h.smooth (show (x,y,e) ∈ region s a b r from
      ⟨hx,hy,he⟩))] with z hz hn
  exact ((hz.comp _ contDiffAt_fst).clm_apply contDiffAt_snd).add
    (hn.comp z (f := fun u : ℝ × Vec s => (u.1,u.2,e)) (by fun_prop))

end Feedback
end ReturnLaws

