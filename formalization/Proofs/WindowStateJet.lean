module

public import Statement
public import Proofs.WindowJetEquation
public import Proofs.WindowEquation
public import Proofs.WindowBranch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## First variation of the two-dimensional scalar chart and its shear -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def model (W : Window n) (f : ℝ → Op n) (η t : ℝ) : Op 2 :=
  Airy.A (W.Q f η) t + W.halfTrace f η t • (1 : Op 2)

def traceJet (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  deriv (fun e => W.halfTrace f e t) 0
def potentialJet (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  deriv (fun e => W.Q f e t) 0
def modelJet (W : Window n) (f : ℝ → Op n) (t : ℝ) : Op 2 :=
  W.potentialJet f t • outer (axis 1) (coordinate 0) + W.traceJet f t • (1 : Op 2)
def stateJet (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  deriv (fun e => W.state f e t) 0

theorem SiteData.model_eq (h : W.SiteData f η t) :
    W.model f η t * W.state f η t =
      η • deriv (W.state f η) t + W.state f η t * W.M f η t := by
  rw [h.equation,model,add_mul,op_smul_mul,one_mul,halfTrace]

theorem compare_shear {N S D R : ℝ → Op 2} {N₁ S₁ D₁ R₁ : Op 2}
    (hn : HasDerivAt N N₁ 0) (hs : HasDerivAt S S₁ 0)
    (hd : HasDerivAt D D₁ 0) (hr : HasDerivAt R R₁ 0)
    (he : ∀ᶠ e in 𝓝 0, N e * S e = D e + S e * R e) :
    D₁ + (S₁ * R 0 + S 0 * R₁) = N₁ * S 0 + N 0 * S₁ :=
  ((hn.fun_mul hs).unique ((hd.fun_add (hs.fun_mul hr)).congr_of_eventuallyEq he)).symm

theorem affine_jet {Q H : ℝ → ℝ} (hq : DifferentiableAt ℝ Q 0)
    (hh : DifferentiableAt ℝ H 0) (B C : Op 2) :
    HasDerivAt (fun e => B + Q e • C + H e • (1 : Op 2))
      (deriv Q 0 • C + deriv H 0 • (1 : Op 2)) 0 :=
  ((hq.hasDerivAt.smul_const C).const_add B).fun_add (hh.hasDerivAt.smul_const (1:Op 2))

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem fixed_state (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.state f)) (0,t) := by
  have hc := (h.coefficients ht).self_of_nhds.state_cd
  simpa only [Function.comp_def,Function.uncurry] using!
    hc.comp ((0:ℝ),t) (f := fun z : ℝ × ℝ => (((0:ℝ),z.1),z.2)) (by fun_prop)

theorem state_jet (ht : t ∈ Icc W.a W.b) :
    HasDerivAt (fun e => W.state f e t) (W.stateJet f t) 0 :=
  (((h.fixed_state ht).comp (0:ℝ) (f := fun e => (e,t)) (by fun_prop)).differentiableAt
    (by simp)).hasDerivAt

theorem model_jet (ht : t ∈ Icc W.a W.b) :
    HasDerivAt (fun e => W.model f e t) (W.modelJet f t) 0 := by
  have hd {V : ℝ → ℝ → ℝ} (hv : ContDiffAt ℝ ∞ (Function.uncurry V) (0,t)) :
      DifferentiableAt ℝ (fun e => V e t) 0 :=
    (hv.comp (0:ℝ) (f := fun e => (e,t)) (by fun_prop)).differentiableAt (by simp)
  exact affine_jet (hd (h.fixed_Q ht)) (hd (h.half_smooth ht))
    (outer (axis 0) (coordinate 1)) (outer (axis 1) (coordinate 0))

theorem fixed_sites (ht : t ∈ Icc W.a W.b) :
    ∀ᶠ e in 𝓝 0, W.SiteData f e t := by
  have hc : Tendsto (fun e : ℝ => ((0:ℝ),e)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hc.eventually h.sites).mono fun _ he => he t ht

theorem state_equation (ht : t ∈ Icc W.a W.b) :
    deriv (W.state f 0) t + (W.stateJet f t * W.M f 0 t +
      W.state f 0 t * groupBlock 2 (W.matrixJet f t)) =
    W.modelJet f t * W.state f 0 t + W.model f 0 t * W.stateJet f t := by
  have he : ∀ᶠ e in 𝓝 0, W.model f e t * W.state f e t =
      e • deriv (W.state f e) t + W.state f e t * W.M f e t :=
    (h.fixed_sites ht).mono fun _ hs => hs.model_eq
  have hd := compare_shear (h.model_jet ht) (h.state_jet ht)
    (parameter_product (h.fixed_state ht)) (h.matrix_jet ht) he
  exact hd

end Family

end Window
end ReturnLaws
