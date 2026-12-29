module

public import Statement
public import Proofs.WindowShear

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact first-order Airy equation in the moving state -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

structure SiteData (W : Window n) (f : ℝ → Op n) (η x : ℝ) : Prop where
  current : ContDiffAt ℝ ∞ f x
  matrix : ContDiffAt ℝ ∞ (W.M f η) x
  chart : InversePair (W.chart f η x) (W.chart f η x).inverse
  trace : ContDiffAt ℝ ∞ (W.traceCoeff f η) x
  potential : ContDiffAt ℝ ∞ (W.Q f η) x
  state : ContDiffAt ℝ ∞ (W.state f η) x
  inv : InversePair (W.state f η x) (W.state f η x).inverse

theorem Family.sites (h : W.Family F) :
    ∀ᶠ q : Param in 𝓝 0, ∀ x ∈ Icc W.a W.b, SiteData W (F q.1) q.2 x := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hl : ContinuousAt (fun q : Site => (q.1.1,q.2)) (0,t) := by fun_prop
  filter_upwards [h.coefficients ht,hl.eventually (h.smooth t ht)] with q hc hf
  have hv : ContDiffAt ℝ ∞ (fun x => (q.1,x)) q.2 := by fun_prop
  have hm := hc.matrix.comp q.2 (f := fun x => (q.1,x)) hv
  have ha := hc.trace.comp q.2 (f := fun x => (q.1,x)) hv
  have hq := hc.smooth.comp q.2 (f := fun x => (q.1,x)) hv
  have hs := hc.state_cd.comp q.2 (f := fun x => (q.1,x)) hv
  refine ⟨hf.comp q.2 (f := fun x => (q.1.1,x)) (by fun_prop),?_,hc.valid,?_,?_,?_,hc.state_inv⟩
  · simpa only [Function.comp_def,Function.uncurry,familyM] using hm
  · simpa only [Function.comp_def,Function.uncurry,traceRate] using ha
  · simpa only [Function.comp_def,Function.uncurry,potential] using hq
  · simpa only [Function.comp_def] using hs

theorem entry_deriv {S : ℝ → Op n} (hs : ContDiffAt ℝ ∞ S x) (i : Fin n) (v : Vec n) :
    HasDerivAt (fun x => coordinate i (S x v)) (coordinate i (deriv S x v)) x := by
  have hh := (coordinate i).hasFDerivAt.comp_hasDerivAt x
    ((hs.differentiableAt (by simp)).hasDerivAt.clm_apply (hasDerivAt_const x v))
  simp only [map_zero,add_zero] at hh
  exact hh

theorem airy_fst (Q : ℝ → ℝ) (x : ℝ) (v : Vec 2) :
    coordinate 0 (Airy.A Q x v) = coordinate 1 v := by
  simp [Airy.A,outer,axis]

theorem airy_snd (Q : ℝ → ℝ) (x : ℝ) (v : Vec 2) :
    coordinate 1 (Airy.A Q x v) = Q x * coordinate 0 v := by
  simp [Airy.A,outer,axis]

namespace SiteData
variable (h : W.SiteData f η x)
include h

theorem first_derivative (v : Vec 2) : coordinate 0 (deriv (W.state f η) x v) = 0 := by
  have hf := entry_deriv h.state 0 v
  simp only [state_fst] at hf
  exact hf.unique (hasDerivAt_const x _)

theorem last_derivative (v : Vec 2) : coordinate 1 (deriv (W.state f η) x v) =
    coordinate 0 (deriv (W.M f η) x v) - deriv (W.traceCoeff f η) x/2 * coordinate 0 v := by
  have hf := entry_deriv h.state 1 v
  simp only [state_snd] at hf
  exact hf.unique ((entry_deriv h.matrix 0 v).sub
    (((h.trace.differentiableAt (by simp)).hasDerivAt.div_const 2).mul_const _))

theorem equation :
    η • deriv (W.state f η) x + W.state f η x * W.M f η x =
      Airy.A (W.Q f η) x * W.state f η x + (W.traceCoeff f η x/2) • W.state f η x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,mul_apply_eq_comp]
  apply Airy.planeVec_ext
  · rw [map_add,map_smul,map_add,map_smul,h.first_derivative,state_fst,airy_fst,
      state_snd,state_fst,smul_eq_mul,smul_eq_mul]
    ring
  rw [map_add,map_smul,map_add,map_smul,h.last_derivative,state_snd,airy_snd,
    state_fst,state_snd,smul_eq_mul,smul_eq_mul]
  unfold Window.Q
  dsimp only
  linear_combination -chart_row h.chart v

end SiteData

end Window
end ReturnLaws
