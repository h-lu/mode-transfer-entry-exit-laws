module

public import Mathlib

/-! Unproved Challenge for independent semantic review. See the correspondence in the audit notes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ReturnLaws

/-! ## Real scales, Euclidean geometry and continuous evolution -/

/-- All sufficiently small positive arguments. Nested uses preserve order. -/
def Small (P : ℝ → Prop) : Prop := ∀ᶠ e in 𝓝[>] (0 : ℝ), P e
/-- The natural logarithm of the reciprocal small parameter. -/
def logScale (e : ℝ) := Real.log (1/e)
/-- Symmetric two-sided comparison with a shared positive constant. -/
def Comparable (C x y : ℝ) := 0 < y ∧ y ≤ C*x ∧ x ≤ C*y

/-- Uniform C^r norm on a closed interval with one-sided endpoint derivatives. -/
def CBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (a b M : ℝ) (f : ℝ → E) :=
  ContDiffOn ℝ r f (Icc a b) ∧ ∀ j ≤ r, ∀ x ∈ Icc a b, ‖iteratedDerivWithin j f (Icc a b) x‖ ≤ M

/-! ## Two real planes represented in complex coordinates -/

/-- The Hilbert norm, ℂ² identified isometrically with ℝ⁴. -/
abbrev Planes := EuclideanSpace ℂ (Fin 2)
/-- Two coordinates in the above space. -/
def pair (z w : ℂ) : Planes := WithLp.toLp 2 (fun i => if i = 0 then z else w)

namespace Planes
/-- Time-dependent action of a real-linear coefficient on two complex planes. -/
abbrev Field := ℝ → Planes → Planes
/-- Successive ordered integral terms, allowing conjugate-linear couplings. -/
def term (A : Field) (e s : ℝ) (z : Planes) : ℕ → ℝ → Planes :=
  Nat.rec (motive := fun _ => ℝ → Planes) (fun _ => z)
    (fun _ previous x => (1/e) • ∫ t in s..x, A t (previous t))
/-- Actual solution series for the prescribed coefficient and initial vector. -/
def flow (A : Field) (e s : ℝ) (z : Planes) (x : ℝ) := ∑' j, term A e s z j x
/-- The ε-scaled real differential equation on the closed interval. -/
def ODE (A : Field) (e a b : ℝ) (Y : ℝ → Planes) :=
  ∀ x ∈ Icc a b, HasDerivWithinAt Y ((1/e) • A x (Y x)) (Icc a b) x
/-- Convergence and unique Cauchy data on the interval, required of the solution series. -/
def Actual (A : Field) (e a b : ℝ) :=
  ∀ s ∈ Icc a b, ∀ z, let Y := flow A e s z
    Y s = z ∧ ODE A e a b Y ∧ (∀ x ∈ Icc a b, Summable (fun j => ‖term A e s z j x‖)) ∧
    ∀ W, W s = z → ODE A e a b W → EqOn W Y (Icc a b)
end Planes

/-! ## Real-linear coupling across a simple frequency crossing, §5.1 -/

/-- All four pairs of direct and conjugate couplings. -/
structure Oscillation where
  μ : Fin 2 → ℝ → ℂ
  b : Fin 2 → Fin 2 → ℝ → ℂ
  c : Fin 2 → Fin 2 → ℝ → ℂ

namespace Oscillation
open Complex
variable (D : Oscillation)
/-- Signed complex gap. -/
def g (x : ℝ) := D.μ 1 x - D.μ 0 x
/-- Hypotheses of Proposition 5.1 with fixed uniform bounds. -/
def Hyp (u v M c₀ ν : ℝ) :=
  (∀ i, CBound 4 (-u) v M (D.μ i) ∧
    (∀ x ∈ Icc (-u) v, c₀ ≤ (D.μ i x).im) ∧ ∀ j,
      CBound 4 (-u) v M (D.b i j) ∧ CBound 4 (-u) v M (D.c i j)) ∧
  D.g 0 = -I * ν ∧ ∀ x ∈ Icc (-u) v, c₀*x^2 ≤ x * (D.g x).re
/-- Real-linear action of the two-plane coefficient, including the diagonal corrections. -/
def field (e : ℝ) : Planes.Field := fun x y =>
  WithLp.toLp 2 fun i =>
    D.μ i x * y i + e * ∑ j, (D.b i j x * y j + D.c i j x * conj (y j))
/-- Normalized second coordinate of the output from the first plane. -/
def V₂₁ (u v e : ℝ) (y : ℂ) :=
  let r := fun x => max (D.μ 0 x).re (D.μ 1 x).re
  Real.exp (-(∫ x in (-u)..v, r x)/e) * Planes.flow (D.field e) e (-u) (pair y 0) v 1
/-- Diagonal correction for the transfer coefficient. -/
def H (x : ℝ) := D.b 1 0 x * exp (∫ t in (0 : ℝ)..x, D.b 0 0 t - D.b 1 1 t)
/-- The full leading-path phase and diagonal transport. -/
def Z (u v e : ℝ) :=
  let f := fun i t => I * (D.μ i t).im / e + D.b i i t
  exp ((∫ t in (-u)..0, f 0 t) + ∫ t in (0 : ℝ)..v, f 1 t)
/-- Gaussian moment integrand for a real crossing variable. -/
def momentFn (ξ : ℝ) (j : ℕ) (t : ℝ) :=
  (t : ℂ)^j * exp (I * ξ * t - deriv D.g 0 * (t : ℂ)^2 / 2)
/-- Exact integral over the line. -/
def moment (ξ : ℝ) (j : ℕ) := ∫ t, D.momentFn ξ j t
/-- The principal square root in the Gaussian expression. -/
def gaussianRoot := exp (log (2*Real.pi / deriv D.g 0) / 2)
/-- The two retained terms of (5.1) per unit complex input. -/
def nearValue (h ξ : ℝ) :=
  h * (D.H 0 * D.moment ξ 0 + h *
    (deriv D.H 0 * D.moment ξ 1 - D.H 0 * iteratedDeriv 2 D.g 0 / 6 * D.moment ξ 3))
/-- Proposition 5.1. Only the lower comparison imposes bounded scaled detuning. -/
def NearSpec : Prop :=
  ∀ u > 0, ∀ v > 0, ∀ M > 0, ∀ c₀ > 0, ∀ L > 0, ∀ β > 0,
    ∃ C > 0, Small fun e => ∀ D : Oscillation, ∀ ν, D.Hyp u v M c₀ ν →
      let h := Real.sqrt e
      let ξ := ν/h
      Planes.Actual (D.field e) e (-u) v ∧ D.Z u v e ≠ 0 ∧
      (∀ j, Integrable (D.momentFn ξ j)) ∧ 0 < D.gaussianRoot.re ∧
      D.moment ξ 0 = D.gaussianRoot * exp (-((ξ : ℂ)^2)/(2*deriv D.g 0)) ∧
      ∀ y : ℂ, ‖y‖ = 1 →
        let w := (D.Z u v e)⁻¹ * D.V₂₁ u v e y
        ‖w - D.nearValue h ξ * y‖ ≤ C*h^3*logScale e ∧
        (|ξ| ≤ L → β ≤ ‖D.b 1 0 0‖ → Comparable C ‖w‖ h)
end Oscillation

/-! The following are the only intentional holes in this module. -/

/-- Proposition 5.1. Unproved statement for review. -/
theorem nearFrequency : Oscillation.NearSpec := by sorry

end ReturnLaws
end
