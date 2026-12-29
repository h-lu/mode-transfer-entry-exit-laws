module

public import Statement
public import Proofs.GlobalFlow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A smooth local solution operator with fixed parameters and variable initial time -/

set_option synthInstance.maxHeartbeats 160000
namespace Flow
variable {E F Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {a b s t u : ℝ}

theorem fst_deriv {x : ℝ} {f : ℝ → E × F} {v : E × F} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => (f t).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

theorem snd_deriv {x : ℝ} {f : ℝ → E × F} {v : E × F} (h : HasDerivAt f v x) :
    HasDerivAt (fun t => (f t).2) v.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

theorem zero_deriv {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (t s : ℝ) : f t = f s :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) _ _

structure Solver (v : Λ → ℝ → E → E) where
  U : Set (Λ × ℝ × E)
  opened : IsOpen U
  field : Λ → ℝ → E → E
  agrees : ∀ p t x, (p,t,x) ∈ U → field p t x = v p t x
  regular : ContDiff ℝ ∞ (fun z : Λ × ℝ × E => field z.1 z.2.1 z.2.2)
  lip : ∃ C, ∀ p t, LipschitzWith C (field p t)
  run : Λ → ℝ → E → ℝ → E
  smooth : ContDiff ℝ ∞ (fun z : Λ × ℝ × E × ℝ => run z.1 z.2.1 z.2.2.1 z.2.2.2)
  init : ∀ p a x, run p a x a = x
  ode : ∀ p a x t, HasDerivAt (run p a x) (field p t (run p a x t)) t

theorem solver [FiniteDimensional ℝ E] [FiniteDimensional ℝ Λ] {K : Set (Λ × ℝ × E)}
    {v : Λ → ℝ → E → E} (hK : IsCompact K)
    (h : SmoothNear (fun z : Λ × ℝ × E => v z.1 z.2.1 z.2.2) K) :
    ∃ S : Solver v, K ⊆ S.U := by
  obtain ⟨f,hf,⟨C,hC⟩,U,hU,hK',ha⟩ := extend hK h
  let V := fun z : Λ × ℝ × E => ((0:Λ),(1:ℝ),f z)
  have hv := (LipschitzWith.const (0:Λ)).prodMk ((LipschitzWith.const (1:ℝ)).prodMk hC)
  have hd : ContDiff ℝ ∞ V :=
    contDiff_const.prodMk (contDiff_const.prodMk hf)
  obtain ⟨Φ,hΦ⟩ := global hv hd
  let Y := fun p a x t => Φ (t-a) (p,a,x)
  have hi (p a x) : Y p a x a = (p,a,x) := by simp [Y,hΦ.init]
  have hh (p a x t) : HasDerivAt (Y p a x) (V (Y p a x t)) t := by
    have h₁ := (hΦ.ode (t-a) (p,a,x)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at h₁
    exact h₁
  have hp (p a x t) : (Y p a x t).1 = p := by
    rw [zero_deriv (f := fun u => (Y p a x u).1) (fun u => fst_deriv (hh p a x u)) t a,hi]
  have ht (p a x t) : (Y p a x t).2.1 = t := by
    have h₁ (u) : HasDerivAt (fun r => (Y p a x r).2.1 - r) 0 u := by
      have h₂ : HasDerivAt (fun r => (Y p a x r).2.1) 1 u :=
        fst_deriv (snd_deriv (hh p a x u))
      simpa using h₂.fun_sub (hasDerivAt_id' u)
    have h₀ := zero_deriv h₁ t a
    rw [hi] at h₀
    simpa [sub_eq_zero] using h₀
  have hsm : ContDiff ℝ ∞ (fun z : Λ × ℝ × E × ℝ =>
      Y z.1 z.2.1 z.2.2.1 z.2.2.2) :=
    hΦ.smooth.comp (f := fun z : Λ × ℝ × E × ℝ => (z.2.2.2-z.2.1,z.1,z.2.1,z.2.2.1)) (by fun_prop)
  refine ⟨⟨U,hU,fun p t x => f (p,t,x),fun p t x hx => ha hx,hf,
    ⟨max 1 C,?_⟩,fun p a x t => (Y p a x t).2.2,hsm.snd.snd,?_,?_⟩,hK'⟩
  · intro p t
    exact (hC.comp ((LipschitzWith.prodMk_left p).comp
      (LipschitzWith.prodMk_left t))).weaken (by simp)
  · intro p a x
    rw [hi]
  intro p a x t
  have h₁ : HasDerivAt (fun u => (Y p a x u).2.2) (f (Y p a x t)) t :=
    snd_deriv (snd_deriv (hh p a x t))
  have h₂ : (p,t,(Y p a x t).2.2) = Y p a x t :=
    Prod.ext (hp _ _ _ _).symm (Prod.ext (ht _ _ _ _).symm rfl)
  rw [h₂]
  exact h₁

end Flow
end ReturnLaws

