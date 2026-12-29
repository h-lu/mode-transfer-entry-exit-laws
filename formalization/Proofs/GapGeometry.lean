module

public import Statement
public import Proofs.GapControl

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The regular eigenline bundle, including both possible choices of sign -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable (R : Plant K D γ ρ)

def origin (R : Plant K D γ ρ) (i : Vec q) (x : ℝ) := R.linear (anchor D (i,x))

theorem origin_eq (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v) :
    R.origin i x = (D i).A₀ x := (R.base_eq hi hx).symm

theorem origin_cd (i : Vec q) : ContDiff ℝ ∞ (R.origin i) :=
  R.linear_cd.comp (f := fun x => anchor D (i,x)) (by simp only [anchor,address]; fun_prop)

def tangent (R : Plant K D γ ρ) (z : Vec q × ℝ) :=
  fderiv ℝ R.linear (anchor D z) (0,1,0,0,0)

theorem tangent_cont : ContinuousOn R.tangent (sites K D) :=
  ((R.linear_cd.continuous_fderiv (by simp)).comp_continuousOn R.base.anchor_cont).clm_apply
    continuousOn_const

theorem origin_deriv (i : Vec q) (x : ℝ) :
    HasDerivAt (R.origin i) (R.tangent (i,x)) x :=
  ((R.linear_cd.differentiable (by simp) (anchor D (i,x))).hasFDerivAt.comp_hasDerivAt x
    (f := fun u => anchor D (i,u))
    ((hasDerivAt_const x (i,(D i).a)).prodMk ((hasDerivAt_id' x).prodMk
      (hasDerivAt_const x ((D i).w₀,(0:Vec n),(0:ℝ))))))

def lines (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  unitLines (regularSites K D) (fun z => (D z.1).A₀ z.2) (fun z => (D z.1).lam z.2)

theorem lines_compact (h : Base K D γ) : IsCompact (lines K D) := by
  apply compact_unitLines h.regular_compact (h.linear_cont.mono regular_subset)
    (h.lam_cont.mono regular_subset)
  intro z hz
  obtain ⟨hl,hv⟩ := (h.entry z.1 hz.1).spectral hz.2
  exact ⟨hl.weaken h.pos.le,_,_,hv.1⟩

theorem axes_mem (h : Base K D γ) (hi : i ∈ K) (hx : x ∈ (D i).regularSet) :
    ((i,x),(D i).r x,(D i).l x) ∈ lines K D :=
  ⟨⟨hi,hx⟩,((h.entry i hi).spectral hx).2⟩

theorem tangents (hi : i ∈ K) (hx : x ∈ (D i).regularSet) :
    let P := D i
    UnitLine.col (P.A₀ x) (R.tangent (i,x)) (P.lam x) (P.r x) (P.l x) = deriv P.r x ∧
    UnitLine.row (P.A₀ x) (R.tangent (i,x)) (P.lam x) (P.r x) (P.l x) = deriv P.l x := by
  have hp := R.base.entry i hi
  have hc : HasDerivWithinAt (D i).A₀ (R.tangent (i,x)) (D i).regularSet x :=
    (R.origin_deriv i x).hasDerivWithinAt.congr
      (fun _ ht => R.base_eq hi ht.1) (R.base_eq hi hx.1)
  exact (UnitLine.along hx (hp.unique _ hx) (fun _ ht => (hp.spectral ht).2)
    ((hp.spectral hx).1.weaken R.base.pos.le) hc
    (((hp.vec.at_point hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
    (((hp.row.at_point hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)).2

abbrev Triple (n : ℕ) := Op n × Vec n × Row n

def triples (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  (fun z : (Vec q × ℝ) × Vec n × Row n => ((D z.1.1).A₀ z.1.2,z.2)) '' lines K D

theorem triples_compact (h : Base K D γ) : IsCompact (triples K D) := by
  have hs : MapsTo Prod.fst (lines K D) (sites K D) := fun _ hz => regular_subset hz.1
  exact (lines_compact h).image_of_continuousOn
    ((h.linear_cont.comp continuousOn_fst hs).prodMk continuousOn_snd)

def trace (R : Plant K D γ ρ) (i : Vec q) (x : ℝ) : Triple n :=
  (R.origin i x,(D i).r x,(D i).l x)

theorem trace_mem (hi : i ∈ K) (hx : x ∈ (D i).regularSet) : R.trace i x ∈ triples K D := by
  rw [trace,R.origin_eq hi hx.1]
  exact ⟨_,axes_mem R.base hi hx,rfl⟩

theorem trace_cd (hi : i ∈ K) (hx : x ∈ (D i).regularSet) : ContDiffAt ℝ ∞ (R.trace i) x :=
  (R.origin_cd i).contDiffAt.prodMk
    (((R.base.entry _ hi).vec.at_point hx).prodMk ((R.base.entry _ hi).row.at_point hx))

theorem trace_deriv (hi : i ∈ K) (hx : x ∈ (D i).regularSet) :
    deriv (R.trace i) x = (R.tangent (i,x),deriv (D i).r x,deriv (D i).l x) :=
  ((R.origin_deriv i x).prodMk
    ((((R.base.entry _ hi).vec.at_point hx).differentiableAt (by simp)).hasDerivAt.prodMk
      (((R.base.entry _ hi).row.at_point hx).differentiableAt (by simp)).hasDerivAt)).deriv

theorem trace_bound :
    ∃ L ≥ 1, ∀ i ∈ K, ∀ x ∈ (D i).regularSet,
      ‖R.trace i x‖ ≤ L ∧ ‖deriv (R.trace i) x‖ ≤ L := by
  have h := R.base
  have hs : MapsTo Prod.fst (lines K D) (sites K D) := fun _ hz => regular_subset hz.1
  have ht := R.tangent_cont.comp continuousOn_fst hs
  have h₀ := UnitLine.cont_tangents (h.linear_cont.comp continuousOn_fst hs) ht
    (h.lam_cont.comp continuousOn_fst hs) continuousOn_snd.fst continuousOn_snd.snd
    (fun _ hz => ((((h.entry _ hz.1.1).spectral hz.1.2).1.weaken h.pos.le).damped hz.2.1))
  obtain ⟨A,hA⟩ := (triples_compact h).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨B,hB⟩ := (lines_compact h).exists_bound_of_continuousOn
    (ht.prodMk (h₀.1.prodMk h₀.2))
  refine ⟨max 1 (max A B),le_max_left _ _,fun i hi x hx =>
    ⟨(hA _ (R.trace_mem hi hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩⟩
  rw [R.trace_deriv hi hx,← (R.tangents hi hx).1,← (R.tangents hi hx).2]
  exact (hB _ (axes_mem h hi hx)).trans ((le_max_right _ _).trans (le_max_right _ _))

end Plant
end Passage
end ReturnLaws
