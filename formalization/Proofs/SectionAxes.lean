module

public import Statement
public import Proofs.SectionEvolution
public import Proofs.GapPieces

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An equation for both orientations on the compact family of unit lines -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)

/-- The inverse is extended only off the compact set. On the spectral
triples it is exactly the reduced resolvent with the leading line shifted. -/
theorem resolvent (h : Base K D γ) :
    ∃ J : Triple n → Op n, ContDiff ℝ ∞ J ∧
      ∀ z ∈ triples K D, J z = (clear z).inverse := by
  have hs : SmoothNear (fun z => (clear z).inverse) (triples K D) := by
    apply SmoothNear.of_eventually
    intro z hz
    have hi := (simple h _ hz).stable.invertible
    filter_upwards [clear_cd.continuous.continuousAt.eventually hi.eventually_nhds] with u hu
    exact hu.contDiffAt_map_inverse.comp u clear_cd.contDiffAt
  obtain ⟨J,hJ,_,V,_,hv,hg⟩ := Flow.extend (triples_compact h) hs
  exact ⟨J,hJ,fun _ hz => hg (hv hz)⟩

def axesField (J : Triple n → Op n) (z : Op n × Op n) (u : Vec n × Row n) :=
  let B := z.2
  let s := u.2 (B u.1)
  let T := J (z.1,u)
  let p := T (s • u.1 - B u.1)
  let v := p - ⟪u.1,p⟫ • u.1
  (v,(s • u.2 - u.2.comp B + u.2 v • u.2).comp T)

theorem axesField_cd {J : Triple n → Op n} (h : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (Function.uncurry (axesField J)) := by
  let Z := (Op n × Op n) × Vec n × Row n
  have hb : ContDiff ℝ ∞ (fun z : Z => z.1.2) := contDiff_fst.snd
  have hv : ContDiff ℝ ∞ (fun z : Z => z.2.1) := contDiff_snd.fst
  have hw : ContDiff ℝ ∞ (fun z : Z => z.2.2) := contDiff_snd.snd
  have ht : ContDiff ℝ ∞ (fun z : Z => J (z.1.1,z.2)) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hs := hw.clm_apply (hb.clm_apply hv)
  have hp := ht.clm_apply ((hs.smul hv).sub (hb.clm_apply hv))
  have hc := hp.sub ((hv.inner ℝ hp).smul hv)
  exact hc.prodMk ((((hs.smul hw).sub (hw.clm_comp hb)).add
    ((hw.clm_apply hc).smul hw)).clm_comp ht)

theorem axesField_eq {J : Triple n → Op n} (h : ∀ z ∈ triples K D, J z = (clear z).inverse)
    (hi : i ∈ K) (hx : x ∈ (D i).regularSet) :
    axesField J (R.origin i x,R.tangent (i,x)) ((D i).r x,(D i).l x) =
      deriv (fun t => ((D i).r t,(D i).l t)) x := by
  have hp := R.base.entry _ hi
  rw [(((hp.vec.at_point hx).differentiableAt (by simp)).hasDerivAt.prodMk
    ((hp.row.at_point hx).differentiableAt (by simp)).hasDerivAt).deriv]
  unfold axesField
  dsimp only
  rw [show (R.origin i x,(D i).r x,(D i).l x) = R.trace i x from rfl,
    h _ (R.trace_mem hi hx),trace,R.origin_eq hi hx.1,clear]
  dsimp only
  have hv := (hp.spectral hx).2
  rw [hv.1.1,map_smul,hv.1.2.2,smul_eq_mul,mul_one]
  exact Prod.ext (R.tangents hi hx).1 (R.tangents hi hx).2

end Plant

end Passage
end ReturnLaws
