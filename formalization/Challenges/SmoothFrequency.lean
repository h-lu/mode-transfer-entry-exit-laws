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

/-! ## First-hit conventions -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Strict initial radial decrease on a nonempty interval. -/
def Enters (y : ℝ → E) (a δ : ℝ) : Prop :=
  ‖y a‖ = δ ∧ ∃ r > a, StrictAntiOn (fun s => ‖y s‖) (Icc a r)
/-- Exclusion after the entrance, including the observation section. -/
def Inside (y : ℝ → E) (δ a b : ℝ) := ∀ x ∈ Ioc a b, ‖y x‖ < δ
/-- First hit from the prescribed sphere. The derivative may vanish. -/
def First (y : ℝ → E) (δ a x : ℝ) : Prop :=
  Enters y a δ ∧ a < x ∧ ‖y x‖ = δ ∧ ∀ s ∈ Ioo a x, ‖y s‖ < δ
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

/-! ## Coefficients of actual smooth functions -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Right Taylor coefficient in ε, with the factorial included. -/
def coeff (i : ℕ) (f : ℝ → E) := (i.factorial : ℝ)⁻¹ • iteratedDerivWithin i f (Ici 0) 0
end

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

/-! ## The three coupled modes, §4.4 -/
namespace Triple
/-- The zero after initial contraction. -/
def b (d : ℝ) := (Real.sqrt (5-4*(max d 0)^2)-1)/2
end Triple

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

/-! ## Exact two-oscillator equation (5.2) -/

/-- Complex-valued coefficient functions in the variable s. -/
structure Oscillator where
  B : ℂ → ℂ
  C : ℂ → ℂ

namespace Oscillator
open Complex
variable (D : Oscillator)
/-- Original system in x, with the full complex phase. -/
def field (e ν : ℝ) : Planes.Field := fun x y =>
  pair ((-1 + I*(1+ν)) * y 0 + e * D.B (x+1) * y 1)
       (e * D.C (x+1) * y 0 + (x+I) * y 1)
/-- Solution from −3. -/
def Y (e ν : ℝ) := Planes.flow (D.field e ν) e (-3) (pair 1 0)
/-- First radius hit, allowing the observation section itself. -/
def Hit (e ν x : ℝ) := x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x
end Oscillator

/-! ## The smooth-only limitation of §5.5 -/
namespace Oscillator
/-- Smooth coefficients C(s,ε) with the prescribed full ε jet. -/
def SmoothOne (C : ℝ → ℝ → ℂ) :=
  SmoothNear (fun q : ℝ × ℝ => C q.1 q.2) (Icc (-2) 5 ×ˢ {0}) ∧
    ∀ s ∈ Icc (-2 : ℝ) 5, C s 0 = 1 ∧ ∀ j : ℕ, 0 < j → coeff j (C s) = 0
/-- Real-interval data of Proposition 5.5. The extension in imaginary s is immaterial. -/
def smoothPair (C : ℝ → ℝ → ℂ) (e : ℝ) : Oscillator :=
  ⟨fun _ => 1, fun s => C s.re e⟩
/-- No common proper nonzero real invariant subspace for the family indexed by x. -/
def Irreducible (A : Planes.Field) :=
  ∀ V : Submodule ℝ Planes, (∀ x ∈ Icc (-3 : ℝ) 4, ∀ y ∈ V, A x y ∈ V) → V = ⊥ ∨ V = ⊤
/-- Proposition 5.5. Fixed ν = 1. Both positive constructions include irreducibility. -/
def SmoothSpec : Prop :=
  (∀ C, SmoothOne C → ∀ tol > 0, Small fun e => ∀ x, (smoothPair C e).Hit e 1 x →
    Real.sqrt 5 - tol < x ∧ x ≤ 4) ∧
  (∀ b ∈ Icc (Real.sqrt 5) 4, ∃ C, SmoothOne C ∧
    ∃ x, Tendsto x (𝓝[>] 0) (𝓝 b) ∧ (Small fun e => let D := smoothPair C e
      Planes.Actual (D.field e 1) e (-3) 4 ∧ Irreducible (D.field e 1) ∧ D.Hit e 1 (x e))) ∧
  (∃ C, SmoothOne C ∧ (Small fun e => let D := smoothPair C e
    Planes.Actual (D.field e 1) e (-3) 4 ∧ Irreducible (D.field e 1) ∧
    Enters (D.Y e 1) (-3) 1 ∧ Inside (D.Y e 1) 1 (-3) 4))
end Oscillator

/-! The following are the only intentional holes in this module. -/

/-- Proposition 5.5, the smooth-data limitation. Unproved statement for review. -/
theorem smoothFrequency : Oscillator.SmoothSpec := by sorry

end ReturnLaws
end
