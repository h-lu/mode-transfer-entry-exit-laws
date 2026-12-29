module

public import Statement
public import Proofs.GapContinuation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Regular intervals and the two short continuations across a boundary -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable (R : Plant K D γ ρ)
open Spectral

theorem simple (h : Base K D γ) : ∀ z ∈ triples K D, Simple z := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨((h.entry _ hz.1.1).spectral hz.1.2).1.weaken h.pos.le,hz.2⟩

def original (hi : i ∈ K) (hab : a < b) (hs : Icc a b ⊆ (D i).regularSet) :
    (D i).Arc a b where
  z := R.trace i
  span := hab
  domain := fun _ ht => (hs ht).1
  cd := fun _ ht => (R.trace_cd hi (hs ht)).of_le (by simp)
  matrix := fun _ ht => R.origin_eq hi (hs ht).1
  line := fun _ ht => ((R.base.entry _ hi).spectral (hs ht)).2

theorem original_bounds :
    ∀ᶠ C : ℝ in atTop, ∀ i, ∀ hi : i ∈ K, ∀ a b, ∀ hab : a < b,
    ∀ hs : Icc a b ⊆ (D i).regularSet, (R.original hi hab hs).Bounds C := by
  obtain ⟨L,_,hL⟩ := R.trace_bound
  have hc := compact_control (A := clear) (triples_compact R.base)
    (fun _ hz => (simple R.base _ hz).stable) (fun _ _ => clear_cd.contDiffAt.of_le (by simp)) L
  filter_upwards [hc,eventually_ge_atTop L] with C hC h₀ i hi a b hab hs
  refine ⟨hC (R.trace i) a b (fun _ ht => R.trace_mem hi (hs ht)) ?_,?_⟩
  · exact fun _ ht => ⟨(R.trace_cd hi (hs ht)).differentiableAt (by simp),(hL i hi _ (hs ht)).2⟩
  exact fun _ ht => ⟨(hL i hi _ (hs ht)).1.trans h₀,(hL i hi _ (hs ht)).2.trans h₀⟩

def Continuation (P : Passage n d m) (C r : ℝ) :=
  ∀ x ∈ P.regularSet, ∀ a b, a < b → Icc a b ⊆ Icc P.a P.v →
    Icc a b ⊆ closedBall x r → ∃ J : P.Arc a b,
      J.Bounds C ∧ J.V x = P.r x ∧ J.L x = P.l x

include R in
theorem extensions :
    ∃ r > 0, ∀ᶠ M : ℝ in atTop, ∀ i ∈ K, Continuation (D i) M r := by
  have hS := triples_compact R.base
  obtain ⟨η,hη,hb⟩ := neighborhood_compact (P := fun p => Below (clear p) 0) hS
    (fun _ hz => clear_cd.continuous.continuousAt.eventually ((simple R.base _ hz).stable.near))
  obtain ⟨C,hC,ε,hε,hc⟩ := branch_uniform hS (simple R.base) hη
  obtain ⟨d,hd,hu⟩ := uniformContinuousOn_iff.mp
    (R.base.sites_compact.uniformContinuousOn_of_continuous R.base.linear_cont) ε hε
  obtain ⟨L,hL⟩ := R.base.sites_compact.exists_bound_of_continuousOn R.tangent_cont
  have hm := compact_control (A := clear) (hS.cthickening (r := η)) hb
    (fun _ _ => clear_cd.contDiffAt.of_le (by simp)) (C*L)
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hm,eventually_ge_atTop C,eventually_ge_atTop (C*L)]
    with M hM h₁ h₂ i hi x hx a b hab hs ht
  obtain ⟨φ,hφ,hw⟩ := hc _ (R.trace_mem hi hx)
  have hw' (t) (hy : t ∈ Icc a b) : R.origin i t ∈ ball (R.trace i x).1 ε := by
    change R.origin i t ∈ ball (R.origin i x) ε
    rw [R.origin_eq hi (hs hy),R.origin_eq hi hx.1]
    refine mem_ball.mpr (hu (i,t) ⟨hi,hs hy⟩ (i,x) ⟨hi,hx.1⟩ ?_)
    rw [Prod.dist_eq,dist_self]
    exact max_lt hd ((mem_closedBall.mp (ht hy)).trans_lt (half_lt_self hd))
  let f := lift φ ∘ R.origin i
  have hf (t) (hy : t ∈ Icc a b) :
      Simple (f t) ∧ f t ∈ cthickening η (triples K D) ∧
      FirstBounds (lift φ) (R.origin i t) C := hw _ (hw' t hy)
  have hg (t) (hy : t ∈ Icc a b) :=
    (hf _ hy).2.2.deriv (R.origin_deriv i t) (hL (i,t) ⟨hi,hs hy⟩) hC.le
  have hline (t) (hy : t ∈ Icc a b) :
      UnitLine ((D i).A₀ t) ((D i).lam t) (f t).2.1 (f t).2.2 := by
    unfold lam
    rw [← R.origin_eq hi (hs hy)]
    exact (hf _ hy).1.2
  let J : (D i).Arc a b := ⟨f,hab,hs,fun t hy =>
    (hf _ hy).2.2.smooth.comp _ ((R.origin_cd i).contDiffAt.of_le (by simp)),
    fun _ hy => R.origin_eq hi (hs hy),hline⟩
  refine ⟨J,⟨hM f a b (fun _ hy => (hf _ hy).2.1) hg,fun _ hy =>
    ⟨(hf _ hy).2.2.norm.trans h₁,(hg _ hy).2.trans h₂⟩⟩,?_,?_⟩
  · exact congrArg (fun z : Triple n => z.2.1) hφ
  exact congrArg (fun z : Triple n => z.2.2) hφ

end Plant
end Passage
end ReturnLaws
