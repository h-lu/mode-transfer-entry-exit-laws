module

public import Statement
public import Proofs.TerminalLaunch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Joint dependence of the terminal shooting solution at positive parameter values -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
  {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
  {X : ℝ → ℝ} {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge} {Z : R.Forward id}

/-- The slow offset in the auxiliary flow stays fixed at the original entry. -/
structure Shooting (R : Plant K D γ ρ) (i : Vec q) where
  run : ℝ → Vec d → Vec n → ℝ → Phase n d
  init : ∀ e w y, run e w y (D i).u = (w,y)
  path : ∀ e > 0, ∀ w y, R.Segment i e (D i).u (D i).v
    (fun x => (run e w y x).1) (fun x => (run e w y x).2)
  cont : ∀ e > 0, ∀ w y x, ContinuousAt
    (fun p : ℝ × Vec d × Vec n => run p.1 p.2.1 p.2.2 x) (e,w,y)

theorem shooting (R : Plant K D γ ρ) (i : Vec q) : Nonempty (R.Shooting i) := by
  let X (s : ℝ) := (D i).u - (D i).a + s
  have hX : LipschitzWith 1 X := LipschitzWith.mk_one (by intro s t; simp [X])
  obtain ⟨F⟩ := R.forward (show ContDiff ℝ ∞ X by unfold X; fun_prop) hX
  let p (e : ℝ) := ((i,(D i).a),e)
  let f (e : ℝ) (w : Vec d) (y : Vec n) (x : ℝ) := F.run (p e) (w,y) ((x-(D i).u)/e)
  refine ⟨f,fun e w y => by simp [f,F.init],?_,?_⟩
  · intro e he w y x _
    let u := (point D i x e (f e w y x).1,(f e w y x).2)
    have hd : HasDerivAt (f e w y) ((1/e) • R.pulse u) x := by
      have h₁ := F.ode (p e) (w,y) ((x-(D i).u)/e)
      have h₂ := h₁.scomp x (((hasDerivAt_id' x).sub_const (D i).u).div_const e)
      simp only [place,p,X,mul_div_cancel₀ _ he.ne',
        show (D i).a + ((D i).u - (D i).a + (x - (D i).u)) = x by ring] at h₂
      exact h₂
    refine ⟨(ReturnLaws.Flow.fst_deriv hd).congr_deriv ?_,ReturnLaws.Flow.snd_deriv hd⟩
    change (1/e) • (e • (R.φ (input u.1 u.2)).2.1 - e • (R.φ (input u.1 0)).2.1) = _
    rw [← smul_sub,smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
    rfl
  intro e he w y x
  exact F.cd.continuous.continuousAt.comp (f := fun v : ℝ × Vec d × Vec n =>
    (p v.1,v.2,(x-(D i).u)/v.1)) (by unfold p; fun_prop (disch := exact he.ne'))

theorem Forward.line_param (Z : R.Forward id) (i : Vec q) (δ : ℝ) (he : 0 < e) (x : ℝ) :
    ContinuousAt (fun t => Z.line i δ t x) e :=
  Z.cd.continuous.continuousAt.comp (f := fun t =>
    (((i,(D i).a),t),((D i).w₀,δ • (D i).θ),(x-(D i).a)/t)) (by fun_prop (disch := exact he.ne'))

end Plant
end Passage
end ReturnLaws
