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
/-- Regularity on an open neighborhood. Values outside it play no role. -/
def SmoothNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E) : Prop :=
  ∃ U, IsOpen U ∧ s ⊆ U ∧ ContDiffOn ℝ ∞ f U
/-- A real Euclidean column. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- A matrix with its Euclidean operator norm and composition product. -/
abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n
/-- Real linear row. -/
abbrev Row (n : ℕ) := Vec n →L[ℝ] ℝ

section
variable {n : ℕ}
/-- Ordinary matrix in the orthonormal basis. -/
def mat (A : Op n) : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A
/-- Linear map associated with an array of entries. -/
def op (f : Fin n → Fin n → ℝ) : Op n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Matrix.of f)
/-- Outer product of a column and a row. -/
def outer (v : Vec n) (l : Row n) : Op n := l.smulRight v
/-- Picard summands for ε U' = A U, integrated in chronological order. -/
def picard (A : ℝ → Op n) (e s : ℝ) : ℕ → ℝ → Op n
  | 0, _ => 1
  | j+1, x => (1/e) • ∫ t in s..x, A t * picard A e s j t
/-- Fundamental matrix, defined from the coefficient by its integral series. -/
def evol (A : ℝ → Op n) (e x s : ℝ) : Op n := ∑' j, picard A e s j x
end

/-! ## Spectral tests -/
section
variable {n : ℕ}
/-- Complex characteristic polynomial, so multiplicities include nonreal modes. -/
def cp (A : Op n) := ((mat A).map (algebraMap ℝ ℂ)).charpoly
/-- Spectral abscissa. Used on nonzero spaces. -/
def absc (A : Op n) : ℝ := sSup {s : ℝ | ∃ z : ℂ, (cp A).eval z = 0 ∧ z.re = s}
/-- A simple real eigenvalue at the top, with a specified strict gap to the rest. -/
def Leader (A : Op n) (l gap : ℝ) : Prop :=
  (cp A).rootMultiplicity (l : ℂ) = 1 ∧
  ∀ z : ℂ, (cp A).eval z = 0 → z ≠ (l : ℂ) → z.re < l - gap
/-- Normalized right column and dual left row on the same real line. -/
def EigenLine (A : Op n) (l : ℝ) (r : Vec n) (w : Row n) : Prop :=
  A r = l • r ∧ w.comp A = l • w ∧ w r = 1
/-- Unit right eigenvector, never a unit-norm condition on the dual. -/
def UnitLine (A : Op n) (l : ℝ) (r : Vec n) (w : Row n) :=
  EigenLine A l r w ∧ ‖r‖ = 1
end

/-! ## Physical system and the canonical reduced coordinates, §2.1 -/

/-- Physical coefficients, entrance, sections, spectral choices, cuts and normalization.
The last field may depend on ε without smoothness. The curves need only be valid locally. -/
structure Passage (n d m : ℕ) where
  g : ℝ → Vec d → Vec n → ℝ → ℝ
  H : ℝ → Vec d → Vec n → ℝ → Vec d
  Q : ℝ → Vec d → Vec n → ℝ → Vec n
  a : ℝ
  w₀ : Vec d
  θ : Vec n
  z₀ : ℝ → Vec d
  u : ℝ
  b : ℝ
  v : ℝ
  r : ℝ → Vec n
  l : ℝ → Row n
  ν : ℝ → ℝ
  left : Fin m → ℝ
  right : Fin m → ℝ
  rate : ℝ → ℝ → ℝ

namespace Passage
variable {n d m q : ℕ} (P : Passage n d m)
/-- Physical reduced velocity, using x as time. -/
def reduced (x : ℝ) (z : Vec d) (e : ℝ) := (P.g x z 0 e)⁻¹ • P.H x z 0 e
/-- Leading-order linearization computed directly on the supplied reduced orbit. -/
def A₀ (x : ℝ) : Op n :=
  fderiv ℝ (fun y => (P.g x (P.z₀ x) y 0)⁻¹ • P.Q x (P.z₀ x) y 0) 0
/-- Unperturbed leading real part and its accumulated growth. -/
def lam (x : ℝ) := absc (P.A₀ x)
/-- Integral of the unperturbed rate. -/
def S (x : ℝ) := ∫ t in P.a..x, P.lam t
/-- Complement of the open cut interiors. Both endpoints must be regular. -/
def regularSet := {x ∈ Icc P.a P.v | ∀ i, x ∉ Ioo (P.left i) (P.right i)}
/-- Common initial and regular-piece assumptions. The upstream use stops at v = u. -/
def EntrySide (γ : ℝ) : Prop :=
  0 < n ∧ P.a < P.u ∧ P.u ≤ P.v ∧ ‖P.θ‖ = 1 ∧
  P.z₀ P.a = P.w₀ ∧ (∀ x ∈ Icc P.a P.v, HasDerivAt P.z₀ (P.reduced x (P.z₀ x) 0) x) ∧
  (∀ i, P.a < P.left i ∧ P.left i < P.right i ∧ P.right i < P.u) ∧
  (∀ i j, i < j → P.right i < P.left j) ∧
  SmoothNear P.r P.regularSet ∧ SmoothNear P.l P.regularSet ∧
  (∀ x ∈ P.regularSet, Leader (P.A₀ x) (P.lam x) γ ∧ UnitLine (P.A₀ x) (P.lam x) (P.r x) (P.l x)) ∧
  P.lam P.a < 0 ∧ (∀ x ∈ Ioc P.a P.u, P.S x < 0) ∧
  ⟪P.θ, P.A₀ P.a P.θ⟫ < 0 ∧ (∀ s : ℝ, s > 0 → ‖NormedSpace.exp (s • P.A₀ P.a) P.θ‖ < 1)
end Passage

/-! ## The bounded frames of (4.1) -/


/-- Blocks are the nonempty fibers of a fixed coordinate labeling. -/
structure Blocks (n k : ℕ) where
  label : Fin n → Fin k
  rate : Fin k → ℝ → ℝ
  J : ℝ → Op n
  B : ℝ → Op n

/-! ## Chronological block paths, Construction 4.1 -/

/-- Exact positive two-block example used in Appendix B. -/
def excursion (g : ℝ → ℝ) : Blocks 2 2 where
  label := id
  rate := fun i x => if i = 0 then 0 else -g x
  J := fun _ => 0
  B := fun _ => op (fun i j => if i = j then 0 else 1)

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
