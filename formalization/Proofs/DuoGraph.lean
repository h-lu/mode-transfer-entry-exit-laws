module

public import Statement
public import Proofs.Sylvester

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A local block graph from the same Sylvester system as the formal reduction -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

open Reduction

def graph (g : ℕ) (q : Op n × Op n) :=
  let D := diagonal n g
  let Z := q.1 * (1 + q.2)
  let R := Z - q.2 * D Z
  D q.2 + (R - D R)

theorem graph_cd (g : ℕ) : ContDiff ℝ ∞ (graph (n := n) g) := by
  let D := diagonal n g
  have hd := D.contDiff (n := ∞)
  have hz : ContDiff ℝ ∞ (fun q : Op n × Op n => q.1 * (1 + q.2)) := by fun_prop
  have hr := hz.sub (contDiff_snd.mul (hd.comp hz))
  exact (hd.comp contDiff_snd).add (hr.sub (hd.comp hr))

theorem graph_partial (hb : blockPart g B = B) :
    HasFDerivAt (fun X => graph g (B,X)) (system g B) 0 := by
  let D := diagonal n g
  let L := ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n)
  have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : Op n)
  have hz : HasFDerivAt (fun X => B * (1 + X)) (L B) 0 := by
    have hv := (hasFDerivAt_const (𝕜 := ℝ) B (0 : Op n)).clm_comp
      ((hasFDerivAt_const (1 : Op n) 0).add hi)
    simp only [zero_add,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_zero,add_zero] at hv
    exact hv
  have hx : HasFDerivAt (fun X => X * D (B * (1 + X))) (L.flip B) 0 := by
    have hv := hi.clm_comp (D.hasFDerivAt.comp 0 hz)
    simp only [id_eq,add_zero,mul_one,Function.comp_apply,D,diagonal_apply,hb,map_zero,
      ContinuousLinearMap.zero_comp,zero_add,ContinuousLinearMap.comp_id] at hv
    exact hv
  have hr := hz.sub hx
  exact D.hasFDerivAt.add (hr.sub (D.hasFDerivAt.comp 0 hr))

theorem implicit_graph (hg : g ≤ n) (hb : blockPart g B = B) (hs : Separated g B) :
    ∃ X : Op n → Op n, X B = 0 ∧ ContDiffAt ℝ ∞ X B ∧
      ∀ᶠ Y in 𝓝 B, graph g (Y,X Y) = 0 := by
  have hc := (graph_cd (n := n) g).contDiffAt (x := (B,0))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : (fderiv ℝ (graph g) (B,0) ∘L ContinuousLinearMap.inr ℝ (Op n) (Op n)).IsInvertible := by
    have hd : HasFDerivAt (fun X => graph g (B,X))
        (fderiv ℝ (graph g) (B,0) ∘L ContinuousLinearMap.inr ℝ (Op n) (Op n)) 0 :=
      (hc.differentiableAt hn).hasFDerivAt.comp 0 (f := fun X => (B,X))
        ((hasFDerivAt_const B 0).prodMk (hasFDerivAt_id _))
    rw [hd.unique (graph_partial hb)]
    exact system_invertible hg hs
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with Y hY
  exact hY.trans (by simp [graph,hb])

end Duo
end ReturnLaws
