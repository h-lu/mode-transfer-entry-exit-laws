module

public import Statement
public import Proofs.FlowUnique

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Commuting the shooting and observation derivatives -/

set_option synthInstance.maxHeartbeats 160000
namespace Flow
variable {E F Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {a b s t u : ℝ}

theorem mixed_deriv {f : ℝ → ℝ → E} (h : ContDiff ℝ ∞ (Function.uncurry f)) (s t : ℝ) :
    HasDerivAt (fun r => deriv (fun q => f q r) s)
      (deriv (fun q => deriv (f q) t) s) t := by
  let A := fderiv ℝ (Function.uncurry f)
  have hf := h.differentiable (by simp)
  have hA : Differentiable ℝ A := (h.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have h₁ (x y : ℝ) : HasDerivAt (fun r => (r,y)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have h₂ (x y : ℝ) : HasDerivAt (fun r => (x,r)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hd₁ : (fun r => deriv (fun q => f q r) s) = fun r => A (s,r) (1,0) :=
    funext fun r => ((hf (s,r)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u,r)) (l := Function.uncurry f) s (h₁ s r)).deriv
  have hd₂ : (fun q => deriv (f q) t) = fun q => A (q,t) (0,1) :=
    funext fun q => ((hf (q,t)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (q,u)) (l := Function.uncurry f) t (h₂ q t)).deriv
  have hm₁ := ((hA (s,t)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u,t)) (l := A) s (h₁ s t)).clm_apply
    (hasDerivAt_const s ((0:ℝ),(1:ℝ)))
  have hm₂ := ((hA (s,t)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (s,u)) (l := A) t (h₂ s t)).clm_apply
    (hasDerivAt_const t ((1:ℝ),(0:ℝ)))
  simp only [map_zero,add_zero,Function.comp_apply] at hm₁ hm₂
  have he := h.contDiffAt (x := (s,t)) |>.isSymmSndFDerivAt (by simp) |>.eq (1,0) (0,1)
  rw [hd₁,hd₂,hm₁.deriv]
  change fderiv ℝ A (s,t) (1,0) (0,1) = _ at he
  rw [he]
  exact hm₂

theorem exchange {f : ℝ → ℝ → E} {v : ℝ → E → E}
    (h : ContDiff ℝ ∞ (Function.uncurry f))
    (hode : ∀ q, HasDerivAt (f q) (v t (f q t)) t)
    (hv : DifferentiableAt ℝ (v t) (f s t)) :
    HasDerivAt (fun r => deriv (fun q => f q r) s)
      (fderiv ℝ (v t) (f s t) (deriv (fun q => f q t) s)) t := by
  have hd : DifferentiableAt ℝ (fun q => f q t) s :=
    (h.differentiable (by simp) (s,t)).comp s (f := fun q => (q,t)) (by fun_prop)
  have hh := mixed_deriv h s t
  have he : (fun q => deriv (f q) t) = (v t) ∘ (fun q => f q t) :=
    funext fun q => (hode q).deriv
  rw [he,(hv.hasFDerivAt.comp_hasDerivAt (f := fun q => f q t) s hd.hasDerivAt).deriv] at hh
  exact hh


namespace Solver
variable {v : Λ → ℝ → E → E} {S : Solver v} {p : Λ} {x : E} {f g : ℝ → E} {I : Set ℝ}

theorem cd (S : Solver v) {p : F → Λ} {a t : F → ℝ} {x : F → E}
    (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a) (hx : ContDiff ℝ ∞ x)
    (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun z => S.run (p z) (a z) (x z) (t z)) :=
  S.smooth.comp (hp.prodMk (ha.prodMk (hx.prodMk ht)))

theorem field_cd (S : Solver v) (p : Λ) (t : ℝ) : ContDiff ℝ ∞ (S.field p t) :=
  S.regular.comp (f := fun x : E => (p,t,x)) (by fun_prop)

theorem run_cd (S : Solver v) (p : Λ) (a : ℝ) {w : ℝ → E} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => S.run p a (w z.1) z.2) :=
  S.cd contDiff_const contDiff_const (hw.comp contDiff_fst) contDiff_snd

def lift (S : Solver v) (p : Λ) (a : ℝ) (w : ℝ → E) (s t : ℝ) :=
  deriv (fun r => S.run p a (w r) t) s

theorem lift_init (S : Solver v) (p : Λ) (a : ℝ) (w : ℝ → E) (s : ℝ) :
    S.lift p a w s a = deriv w s := by simp [lift,S.init]

theorem lift_ode (S : Solver v) (p : Λ) (a s t : ℝ) {w : ℝ → E} (hw : ContDiff ℝ ∞ w) :
    HasDerivAt (S.lift p a w s)
      (fderiv ℝ (S.field p t) (S.run p a (w s) t) (S.lift p a w s t)) t :=
  exchange (f := fun r => S.run p a (w r)) (v := S.field p)
    (S.run_cd p a hw) (fun _ => S.ode p a _ t)
    ((S.field_cd p t).differentiable (by simp) _)

theorem field_deriv (h : (p,t,x) ∈ S.U) :
    fderiv ℝ (S.field p t) x = fderiv ℝ (v p t) x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hc : ContinuousAt (fun y : E => (p,t,y)) x := by fun_prop
  filter_upwards [hc.eventually (S.opened.eventually_mem h)] with y hy
  exact S.agrees _ _ _ hy

theorem Valid.linearized {w : ℝ → E} (h : S.Valid p a (w s) b)
    (hw : ContDiff ℝ ∞ w) (ht : t ∈ uIcc a b) :
    HasDerivAt (S.lift p a w s)
      (fderiv ℝ (v p t) (S.run p a (w s) t) (S.lift p a w s t)) t := by
  rw [← field_deriv (h t ht)]
  exact S.lift_ode p a s t hw

end Solver
end Flow
end ReturnLaws

