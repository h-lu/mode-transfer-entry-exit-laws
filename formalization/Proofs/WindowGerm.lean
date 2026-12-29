module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Locality of the recursively corrected basis and the current pair polynomial -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Reduction
variable {g : ℝ → Op n}

theorem basis_germ (W : Window n) (he : f =ᶠ[𝓝 t] g) : W.basis f =ᶠ[𝓝 t] W.basis g := by
  filter_upwards [he] with x hx
  simp only [Window.basis,projected,hx]

theorem moved_germ {R S : ℝ → ℝ → Op n}
    (he : f =ᶠ[𝓝 t] g) (hr : ∀ᶠ x in 𝓝 t, ∀ e, R e x = S e x) :
    ∀ᶠ x in 𝓝 t, (fun e => moved f (R e) e x) = (fun e => moved g (S e) e x) := by
  filter_upwards [he,hr,hr.eventually_nhds] with x hx hu hv
  funext e
  have hd : R e =ᶠ[𝓝 x] S e := hv.mono fun _ h => h e
  rw [moved,moved,hx,hu e,hd.deriv_eq]

theorem reduction_germ (W : Window n) (he : f =ᶠ[𝓝 t] g) (j : ℕ) :
    ∀ᶠ x in 𝓝 t, ∀ e, Reduction.basis 2 (fun _ => f) (W.basis f) j e x =
      Reduction.basis 2 (fun _ => g) (W.basis g) j e x := by
  induction j with
  | zero =>
    filter_upwards [W.basis_germ he] with x hx e
    rw [Reduction.basis,Reduction.basis,hx]
  | succ j ih =>
    filter_upwards [ih,moved_germ he ih] with x h₁ h₂ e
    rw [Reduction.basis,Reduction.basis]
    dsimp only
    rw [h₁ e]
    have h₀ := congrFun h₂ 0
    rw [h₀,h₂]

theorem M_germ (W : Window n) (he : f =ᶠ[𝓝 t] g) (e : ℝ) :
    W.M f e =ᶠ[𝓝 t] W.M g e := by
  filter_upwards [moved_germ he (W.reduction_germ he 3)] with x hx
  unfold M polynomial trunc
  apply Finset.sum_congr rfl
  intro i _
  unfold term full
  rw [hx]

theorem scalar_germ (W : Window n) (he : f =ᶠ[𝓝 t] g) (e : ℝ) :
    W.scalar f e =ᶠ[𝓝 t] W.scalar g e := by
  have hm := W.M_germ he e
  filter_upwards [hm,hm.deriv] with x hx hd
  simp only [scalar,chart,hx,hd]

theorem Q_germ (W : Window n) (he : f =ᶠ[𝓝 t] g) (e : ℝ) :
    W.traceCoeff f e t = W.traceCoeff g e t ∧ W.Q f e t = W.Q g e t := by
  have hs := W.scalar_germ he e
  have hh : W.traceCoeff f e =ᶠ[𝓝 t] W.traceCoeff g e :=
    hs.mono fun _ h => DFunLike.congr_fun h _
  exact ⟨hh.self_of_nhds,by simp only [Q,hh.self_of_nhds,hh.deriv_eq,hs.self_of_nhds]⟩

end Window
end ReturnLaws
