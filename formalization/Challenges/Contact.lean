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
/-- Sign, including zero. -/
def sgn (a : ℝ) : ℝ := Real.sign a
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
/-- Outer product of a column and a row. -/
def outer (v : Vec n) (l : Row n) : Op n := l.smulRight v
/-- Picard summands for ε U' = A U, integrated in chronological order. -/
def picard (A : ℝ → Op n) (e s : ℝ) : ℕ → ℝ → Op n
  | 0, _ => 1
  | j+1, x => (1/e) • ∫ t in s..x, A t * picard A e s j t
/-- Fundamental matrix, defined from the coefficient by its integral series. -/
def evol (A : ℝ → Op n) (e x s : ℝ) : Op n := ∑' j, picard A e s j x
/-- Convergence, initial condition, genuine differential equation and composition law. -/
def Evolves (A : ℝ → Op n) (e a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, evol A e s s = 1 ∧ ∀ x ∈ Icc a b,
    Summable (fun j => ‖picard A e s j x‖) ∧
    HasDerivWithinAt (fun t => evol A e t s) ((1/e) • (A x * evol A e x s)) (Icc a b) x ∧
    ∀ t ∈ Icc a b, evol A e x t * evol A e t s = evol A e x s
/-- Normalization by the actual rate integral, including nonsmooth rates. -/
def normEvol (A : ℝ → Op n) (l : ℝ → ℝ) (e x s : ℝ) : Op n :=
  Real.exp (-(∫ t in s..x, l t)/e) • evol A e x s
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
/-- First hit in a terminal continuation that starts strictly inside. -/
def LocalHit (y : ℝ → E) (δ u x : ℝ) :=
  u < x ∧ ‖y x‖ = δ ∧ ∀ s ∈ Ico u x, ‖y s‖ < δ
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
/-- The IVP defining a reduced chart, including the portion back to entry. -/
def ChartPath (w : Vec d) (e x : ℝ) (z : ℝ → Vec d) : Prop :=
  z P.a = w ∧ ∀ t ∈ uIcc P.a x, 0 < P.g t (z t) 0 e ∧ HasDerivAt z (P.reduced t (z t) e) t
/-- The flow value Z, selected from the reduced IVP. Its validity is a conclusion. -/
def Z (x : ℝ) (w : Vec d) (e : ℝ) :=
  (Classical.epsilon (P.ChartPath w e x)) x
/-- Inverse slow speed in straightened coordinates. -/
def k (x : ℝ) (w : Vec d) (y : Vec n) (e : ℝ) := (P.g x (P.Z x w e) y e)⁻¹
/-- The fast vector field per unit slow displacement. -/
def F (x : ℝ) (w : Vec d) (y : Vec n) (e : ℝ) := P.k x w y e • P.Q x (P.Z x w e) y e
/-- The nontrivial slow displacement after straightening the zero section. -/
def G (x : ℝ) (w : Vec d) (y : Vec n) (e : ℝ) : Vec d :=
  (fderiv ℝ (fun z => P.Z x z e) w).inverse
    (P.k x w y e • P.H x (P.Z x w e) y e - P.reduced x (P.Z x w e) e)
end Passage

/-! ## Trajectories in x and in elapsed physical time -/

/-- A trajectory in the straightened chart, with an elapsed clock fixed at entry. -/
structure Track (n d : ℕ) where
  w : ℝ → Vec d
  y : ℝ → Vec n
  T : ℝ → ℝ
deriving Inhabited

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- Physical z along a straightened solution. -/
def z (e : ℝ) (Y : Track n d) (x : ℝ) := P.Z x (Y.w x) e
/-- Equations in (2.2) without the clock. Used also in the mixed problem. -/
def Straight (e a b : ℝ) (w : ℝ → Vec d) (y : ℝ → Vec n) :=
  ∀ x ∈ Icc a b, HasDerivAt w (P.G x (w x) (y x) e) x ∧
    HasDerivAt y ((1/e) • P.F x (w x) (y x) e) x
/-- Both descriptions of the motion. The inverse clock obeys the original (2.1). -/
def Travels (δ e b : ℝ) (Y : Track n d) : Prop :=
  Y.w P.a = P.w₀ ∧ Y.y P.a = δ • P.θ ∧ Y.T P.a = 0 ∧
  P.Straight e P.a b Y.w Y.y ∧ StrictMonoOn Y.T (Icc P.a b) ∧
  (∀ x ∈ Icc P.a b, 0 < P.k x (Y.w x) (Y.y x) e ∧
    HasDerivAt Y.T (P.k x (Y.w x) (Y.y x) e / e) x) ∧
  ∃ X : ℝ → ℝ, (∀ x ∈ Icc P.a b, X (Y.T x) = x) ∧
    ∀ t ∈ Icc 0 (Y.T b), let x := X t
      let zt := P.z e Y x
      x ∈ Icc P.a b ∧ Y.T x = t ∧ HasDerivAt X (e * P.g x zt (Y.y x) e) t ∧
      HasDerivAt (P.z e Y ∘ X) (e • P.H x zt (Y.y x) e) t ∧
      HasDerivAt (Y.y ∘ X) (P.Q x zt (Y.y x) e) t
end Passage

/-- Uniform C^r norm on a closed interval with one-sided endpoint derivatives. -/
def CBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (a b M : ℝ) (f : ℝ → E) :=
  ContDiffOn ℝ r f (Icc a b) ∧ ∀ j ≤ r, ∀ x ∈ Icc a b, ‖iteratedDerivWithin j f (Icc a b) x‖ ≤ M

/-! ## Histories at a prescribed terminal input -/

/-- An arbitrary earlier history, used only for the no-earlier-hit premise. -/
structure Past (d : ℕ) where
  a : ℝ
  y : ℝ → Vec d

namespace Past
variable {d : ℕ} (P : Past d)
/-- A safe history has entered strictly and stayed inside up to and including s. -/
def Safe (δ s : ℝ) (v : Vec d) :=
  P.a < s ∧ P.y s = v ∧ ContinuousOn P.y (Icc P.a s) ∧ Enters P.y P.a δ ∧ Inside P.y δ P.a s
/-- Concatenation at the given initial value. -/
def join (s : ℝ) (y : ℝ → Vec d) (x : ℝ) := if x ≤ s then P.y x else y x
end Past

/-- A first hit after s and first return for every compatible earlier history. -/
def Arrives {d : ℕ} (y : ℝ → Vec d) (δ s x : ℝ) :=
  LocalHit y δ s x ∧ ∀ P : Past d, P.Safe δ s (y s) → First (P.join s y) δ P.a x
/-- Strict exclusion including s and the observation section. -/
def Stays {d : ℕ} (y : ℝ → Vec d) (δ s x : ℝ) :=
  s ≤ x ∧ (∀ t ∈ Icc s x, ‖y t‖ < δ) ∧
    ∀ P : Past d, P.Safe δ s (y s) → Inside (P.join s y) δ P.a x

/-! ## Terminal linear contact. d is the fast dimension and n the order of contact. -/

/-- Terminal linear data. The input may vary with ε without any differentiability. -/
structure Contact (d : ℕ) where
  u : ℝ
  b : ℝ
  v : ℝ
  A : ℝ → ℝ → Op d
  S : ℝ → ℝ
  r : ℝ → Vec d
  l : ℝ → Row d
  input : ℝ → Vec d

namespace Contact
variable {d : ℕ} (P : Contact d)
/-- Real top rate at ε = 0. -/
def lam (x : ℝ) := absc (P.A 0 x)
/-- The nonzero leading Taylor coefficient of S at the contact point. -/
def α (n : ℕ) := iteratedDeriv n P.S P.b / (n.factorial : ℝ)
/-- Regularity, accumulated action, and the signed order-n jet (8.1). -/
def Regular (n : ℕ) :=
  0 < d ∧ 2 ≤ n ∧ P.u < P.b ∧ P.b < P.v ∧
  SmoothNear (fun z : ℝ × ℝ => P.A z.1 z.2) ({0} ×ˢ Icc P.u P.v) ∧
  SmoothNear P.S (Icc P.u P.v) ∧ SmoothNear P.r (Icc P.u P.v) ∧ SmoothNear P.l (Icc P.u P.v) ∧
  (∀ x ∈ Icc P.u P.v, Leader (P.A 0 x) (P.lam x) 0 ∧
    UnitLine (P.A 0 x) (P.lam x) (P.r x) (P.l x) ∧ HasDerivAt P.S (P.lam x) x) ∧
  (∀ x ∈ Ico P.u P.b, P.S x < 0) ∧ (∀ j < n, iteratedDeriv j P.S P.b = 0) ∧
  (-1:ℝ)^n * P.α n < 0
/-- The increasing local action coordinate, including its orientation at zero. -/
def Coordinate (n : ℕ) (T : ℝ) (X : ℝ → ℝ) :=
  SmoothNear X (Icc (-T) T) ∧ X 0 = P.b ∧ deriv X 0 = 1 ∧ StrictMonoOn X (Icc (-T) T) ∧
  ∀ t ∈ Icc (-T) T, X t ∈ Ioo P.u P.v ∧ 0 < deriv X t ∧ P.S (X t) = P.α n*t^n
/-- Local inverse X, whose existence is part of Lemma 8.1 in the candidate. -/
def X (n : ℕ) := Classical.epsilon fun f => ∃ T > 0, P.Coordinate n T f
/-- Linear continuation. -/
def Y (e x : ℝ) := evol (P.A e) e x P.u (P.input e)
/-- Normalized linear continuation. -/
def Z (e x : ℝ) := Real.exp (-P.S x/e) • P.Y e x
/-- Exact signed terminal test. -/
def D (e : ℝ) := P.l P.v (P.Z e P.v)
/-- The one-sided input bound in (8.2) with log⁺0 = 0. -/
def Upper :=
  Tendsto (fun e => e * max (Real.log ‖P.Z e P.u‖) 0) (𝓝[>] 0) (𝓝 0)
/-- Full subexponential tests in (8.2), guarding the logarithm of the tested scalar. -/
def Controlled :=
  P.Upper ∧ (Small fun e => P.D e ≠ 0) ∧
    Tendsto (fun e => e * Real.log |P.D e|) (𝓝[>] 0) (𝓝 0)
/-- Actual linear height at b. -/
def height (δ e : ℝ) := ‖P.Y e P.b‖ / δ
/-- Slow modulation in x. -/
def modulation (e x : ℝ) := ‖P.Z e x‖ / ‖P.Z e P.b‖
/-- Slow modulation in the coordinate t. -/
def R (n : ℕ) (e t : ℝ) := P.modulation e (P.X n t)
/-- Actual normalized direction. -/
def unit (e x : ℝ) := ‖P.Y e x‖⁻¹ • P.Y e x
/-- Leading dual propagated backwards to x. -/
def back (e x : ℝ) := (P.l P.v).comp (normEvol (P.A e) P.lam e P.v x)
/-- Dual normalized with the actual direction, (8.6). -/
def dual (e x : ℝ) := (P.back e x (P.unit e x))⁻¹ • P.back e x
/-- First-order transport rate with the derivative of the moving leading vector. -/
def transport (x : ℝ) :=
  P.l x (deriv (fun t => P.A t x) 0 (P.r x)) - P.l x (deriv P.r x)
/-- Actual homogeneous evolution and its initial data. -/
def Linear (e : ℝ) :=
  Evolves (P.A e) e P.u P.v ∧ P.Y e P.u = P.input e ∧
    ∀ x ∈ Icc P.u P.v, HasDerivAt (P.Y e) ((1/e) • P.A e x (P.Y e x)) x
end Contact

namespace Contact
variable {d : ℕ} (P : Contact d)
/-- Direction, dual and modulation and all their derivatives through j. -/
def Directions (j : ℕ) (a b C e : ℝ) :=
  let σ := sgn (P.D e)
  (∀ x ∈ Icc a b, 0 < ‖P.Y e x‖ ∧ P.back e x (P.unit e x) ≠ 0 ∧
    P.dual e x (P.unit e x) = 1) ∧
  CBound j a b (C*e) (fun x => P.unit e x - σ • P.r x) ∧
  CBound j a b (C*e) (fun x => P.dual e x - σ • P.l x) ∧
  CBound j a b (C*e) (fun x => P.modulation e x - Real.exp (∫ t in P.b..x, P.transport t))
/-- Exact local form and the derivative estimates in the t coordinate. -/
def Height (n j : ℕ) (δ T C e : ℝ) :=
  let X := P.X n
  let estimate := |P.D e| / δ * Real.exp (-(∫ x in P.b..P.v, P.transport x))
  0 < estimate ∧ 0 < P.height δ e ∧ |P.height δ e/estimate - 1| ≤ C*e ∧ P.R n e 0 = 1 ∧
  (∀ t ∈ Icc (-T) T, 0 < P.R n e t ∧
    ‖P.Y e (X t)‖ = δ * P.height δ e * P.R n e t * Real.exp (P.α n*t^n/e)) ∧
  CBound j (-T) T (C*e) (fun t => P.R n e t - Real.exp (∫ x in P.b..X t, P.transport x))
end Contact

/-- Lemma 8.1 and the local coordinate, including the alternative exponential exclusion. -/
def HeightSpec : Prop :=
  ∀ d n : ℕ, ∀ P : Contact d, P.Regular n →
    (Small fun T => P.Coordinate n T (P.X n)) ∧ (Small fun e => P.Linear e) ∧
    ∀ δ > 0,
      (P.Controlled →
        (Tendsto (fun e => e * Real.log (P.height δ e)) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ a ∈ Ioo P.u P.b, ∀ b ∈ Ioo P.b P.v, ∀ j,
          ∃ C > 0, Small fun e => P.Directions j a b C e) ∧
        ∀ T > 0, P.Coordinate n T (P.X n) → ∀ j, ∃ C > 0, Small fun e => P.Height n j δ T C e) ∧
      (P.Upper → ∀ c > 0, (Small fun e => |P.D e| ≤ Real.exp (-c/e)) →
        ∃ b ∈ Ioo P.b P.v, Small fun e => Stays (P.Y e) δ P.u b)

/-! ## Derivative partition and the cell polynomial of Theorem 8.2 -/
namespace Cell
/-- The first nonvanishing derivative determines the multiplicity. -/
def Order (f : ℝ → ℝ) (x : ℝ) (m : ℕ) :=
  0 < m ∧ (∀ i < m, iteratedDeriv i f x = 0) ∧ iteratedDeriv m f x ≠ 0
/-- Enumerate exactly the zeros in the closed interval and count with multiplicities. -/
def Count (n : ℕ) (T : ℝ) (f : ℝ → ℝ) :=
  ∃ F : Finset ℝ, ∃ m : ℝ → ℕ,
    (∀ t, t ∈ F ↔ t ∈ Icc (-T) T ∧ f t = 0) ∧
    (∀ t ∈ F, Order f t (m t)) ∧ ∑ t ∈ F, m t ≤ n
/-- Endpoints and every derivative zero through order n−1. -/
def knots (n : ℕ) (T : ℝ) (f : ℝ → ℝ) :=
  {t ∈ Icc (-T) T | t = -T ∨ t = T ∨ ∃ j ∈ Ico 1 n, iteratedDeriv j f t = 0}
/-- Consecutive partition points. -/
def Adjacent (n : ℕ) (T : ℝ) (f : ℝ → ℝ) (l r : ℝ) :=
  l < r ∧ l ∈ knots n T f ∧ r ∈ knots n T f ∧ ∀ t ∈ Ioo l r, t ∉ knots n T f
/-- The first qualifying cell, including a hit at a shared endpoint. -/
def Initial (n : ℕ) (T : ℝ) (f : ℝ → ℝ) (l r : ℝ) :=
  Adjacent n T f l r ∧ f l * f r ≤ 0 ∧
    ∀ a b, Adjacent n T f a b → b ≤ l → 0 < f a * f b
/-- The endpoint of smaller modulus, choosing the left in a tie. -/
def anchor (f : ℝ → ℝ) (j : ℕ) (l r : ℝ) :=
  if |iteratedDeriv j f l| ≤ |iteratedDeriv j f r| then l else r
/-- A polynomial antiderivative with zero constant coefficient. -/
def primitive (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    Polynomial.monomial (i+1) (p.coeff i / ((i : ℝ)+1))
/-- After k downward steps the result is p_(n−k), seeded by n!α. -/
def descend (n : ℕ) (α l r : ℝ) (f : ℝ → ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.C ((n.factorial : ℝ)*α)
  | k+1 =>
    let j := n-(k+1)
    let a := anchor f j l r
    let p := primitive (descend n α l r f k)
    p + Polynomial.C (iteratedDeriv j f a - p.eval a)
/-- Integrate p₁ and fix both endpoint values by affine interpolation.
The constant sign on the open cell cancels in the normalized integral of |p₁|. -/
def hermite (n : ℕ) (α l r : ℝ) (f : ℝ → ℝ) :=
  let q := primitive (descend n α l r f (n-1))
  Polynomial.C (f l) + Polynomial.C ((f r - f l)/(q.eval r - q.eval l)) *
    (q - Polynomial.C (q.eval l))
/-- A genuine polynomial root and the two-sided relative endpoint-distance error. -/
def Approx (n : ℕ) (α l r t e C : ℝ) (f : ℝ → ℝ) :=
  let p := descend n α l r f (n-1)
  let w := fun x => |p.eval x|
  let h := hermite n α l r f
  h.natDegree ≤ n ∧ h.eval l = f l ∧ h.eval r = f r ∧ f r ≠ f l ∧
  (∀ x ∈ Ioo l r, 0 < w x) ∧ 0 < (∫ x in l..r, w x) ∧
  ∃ z ∈ Ioo l r, h.eval z = 0 ∧
    (∫ x in l..z, w x)/(∫ x in l..r, w x) = -f l / (f r - f l) ∧
    |z - t| ≤ C*e*min (t-l) (r-t)
end Cell

namespace Contact
variable {d : ℕ} (P : Contact d)
/-- The logarithmic height transmitted to b. -/
def H (δ e : ℝ) := Real.log (P.height δ e)
/-- The slow logarithmic correction. -/
def logR (n : ℕ) (e t : ℝ) := Real.log (P.R n e t)
/-- Actual log norm relative to the radius, multiplied by ε. -/
def f (n : ℕ) (δ e t : ℝ) := P.α n*t^n + e*(P.H δ e + P.logR n e t)
/-- Height for equality at the specified coordinate. -/
def level (n : ℕ) (e t : ℝ) := -P.α n*t^n/e - P.logR n e t
/-- Exact minimum over the closed observation interval. -/
def threshold (n : ℕ) (T e : ℝ) := sInf (P.level n e '' Icc (-T) T)
/-- First zero reached by the continued trajectory, with the hit allowed at T. -/
def Touch (n : ℕ) (δ T e t : ℝ) :=
  t ∈ Icc (-T) T ∧ P.f n δ e t = 0 ∧ Arrives (P.Y e) δ P.u (P.X n t)
/-- Exact clock increment for any continuous positive reciprocal speed on this interval. -/
def Clock (n : ℕ) (T e t C : ℝ) :=
  let X := P.X n
  let I := Icc P.u (X T)
  ∀ k : ℝ → ℝ, ContinuousOn k I → (∀ x ∈ I, 0 < k x) → ∀ start : ℝ,
    let time := fun x => start + (∫ s in P.u..x, k s)/e
    time P.u = start ∧ (∀ x ∈ I, HasDerivWithinAt time (k x/e) I x) ∧
    (∀ W : ℝ → ℝ, W P.u = start → (∀ x ∈ I, HasDerivWithinAt W (k x/e) I x) →
      W (X t) - W P.u = (∫ s in P.u..X t, k s)/e) ∧
    ∀ M > 0, (∀ x ∈ I, k x ≤ M) → ∀ z ∈ Icc (-T) T,
      |X z - X t| ≤ C*|z-t| ∧ |time (X z) - time (X t)| ≤ C*M*|z-t|/e
/-- The exact even-order decision, with attained threshold and stationary equality. -/
def EvenTest (n : ℕ) (δ T e : ℝ) :=
  let H := P.H δ e
  let cut := P.threshold n T e
  let f := P.f n δ e
  (∃ s ∈ Ioo (-T) T, P.level n e s = cut ∧ deriv f s = 0 ∧
    ∀ z ∈ Icc (-T) T, cut ≤ P.level n e z) ∧
  ((∃ t, P.Touch n δ T e t) ↔ cut ≤ H) ∧
  (Stays (P.Y e) δ P.u (P.X n T) ↔ H < cut) ∧
  (H = cut → ∀ t, P.Touch n δ T e t → deriv f t = 0 ∧
    deriv (fun x => ‖P.Y e x‖) (P.X n t) = 0)
/-- Part (1), prehistory, physical exit and interpolation at the first interior zero. -/
def Decision (n : ℕ) (δ T e C ξ tol : ℝ) :=
  let X := P.X n
  let f := P.f n δ e
  P.Linear e ∧ Stays (P.Y e) δ P.u (X (-T)) ∧
  (∀ x ∈ Icc P.u (X (-T)), ‖P.Y e x‖ ≤ C * Real.exp (-ξ/e)) ∧
  0 < P.height δ e ∧ P.logR n e 0 = 0 ∧
  (∀ s ∈ Icc (-T) T, 0 < ‖P.Y e (X s)‖ ∧ f s = e*Real.log (‖P.Y e (X s)‖/δ) ∧
    (f s = 0 ↔ ‖P.Y e (X s)‖ = δ) ∧ (f s = 0 ↔ P.H δ e = P.level n e s)) ∧
  Cell.Count n T f ∧ (Cell.knots n T f).Finite ∧
  (Odd n → ∃ t, P.Touch n δ T e t) ∧ (Even n → P.EvenTest n δ T e) ∧
  ∀ t, P.Touch n δ T e t → |X t - P.b| < tol ∧
    P.Y e (X t) = δ • P.unit e (X t) ∧ P.Clock n T e t C ∧
    ∃ l r, Cell.Initial n T f l r ∧ t ∈ Icc l r ∧
      (t ∈ Ioo l r → Cell.Approx n (P.α n) l r t e C f)
end Contact

namespace Contact
variable {d : ℕ} (P : Contact d)
/-- The lower coefficients of the local jet in Theorem 8.2(2). -/
def jet (n : ℕ) (δ e : ℝ) (j : ℕ) :=
  if j = 0 then P.H δ e else iteratedDeriv j (P.logR n e) 0 / (j.factorial : ℝ)
/-- Maximum scale R, kept distinct from the slow modulation R_ε. -/
def radius (n : ℕ) (δ e : ℝ) :=
  sSup {s : ℝ | ∃ j < n, s = (e*|P.jet n δ e j|) ^ (1 / ((n-j : ℕ) : ℝ))}
/-- The scaled jet polynomial for positive R. -/
def jetPoly (n : ℕ) (δ e z : ℝ) :=
  let R := P.radius n δ e
  P.α n * z^n + ∑ j ∈ Finset.range n, e * P.jet n δ e j / R^(n-j) * z^j
/-- Real zeros in the observation interval, counted as points for localization. -/
def Zero (n : ℕ) (δ T e t : ℝ) := t ∈ Icc (-T) T ∧ P.f n δ e t = 0
/-- Zero-jet case and localization, including scaled band membership. -/
def Localization (n : ℕ) (δ T e C : ℝ) :=
  let R := P.radius n δ e
  0 ≤ R ∧ (R = 0 → ∀ t, P.Zero n δ T e t ↔ t = 0) ∧
  (0 < R → ∀ t, P.Zero n δ T e t →
    |t| ≤ C*R ∧ |P.jetPoly n δ e (t/R)| ≤ C*e)
/-- Control on bounded scaled intervals in C^n. -/
def Rescaling (n : ℕ) (δ T e L C : ℝ) :=
  let R := P.radius n δ e
  0 < R → R*L ≤ T ∧
    CBound n (-L) L (C*e) (fun z => P.f n δ e (R*z)/R^n - P.jetPoly n δ e z)
/-- A simple zero of the jet yields a unique zero on a fixed scaled neighborhood. -/
def SimpleTransfer (n : ℕ) (δ T e β r C : ℝ) :=
  let R := P.radius n δ e
  let p := P.jetPoly n δ e
  0 < R → ∀ z, p z = 0 → β ≤ |deriv p z| →
    ∃ t, P.Zero n δ T e t ∧ |t/R-z| < r ∧ |t-R*z| ≤ C*e*R ∧
      ∀ t', P.Zero n δ T e t' → |t'/R-z| < r → t' = t
/-- Every interval in the polynomial sublevel set, hence every connected band. -/
def Bands (n : ℕ) (δ e L C : ℝ) :=
  0 < P.radius n δ e → ∀ a b : ℝ, a ≤ b →
    (∀ z ∈ Icc a b, |P.jetPoly n δ e z| ≤ L*e) → b-a ≤ C * e^(1/(n:ℝ))
end Contact

/-- Boundary-layer scale in Theorem 8.2(3). -/
def zeta (n : ℕ) (e : ℝ) := e ^ (1/((n : ℝ)-1))

namespace Contact
variable {d : ℕ} (P : Contact d)
/-- Along a possibly sparse set of parameters the logarithmic height dominates ζ. -/
def Large (n : ℕ) (δ : ℝ) (E : Set ℝ) :=
  ∀ M > 0, Small fun e => e ∈ E → M*zeta n e < |P.H δ e|
/-- The least real root and the signed relative correction (8.14). -/
def LargeLaw (n : ℕ) (δ T e C : ℝ) :=
  let H := P.H δ e
  (Even n → H < 0 → Stays (P.Y e) δ P.u (P.X n T)) ∧
  (Odd n ∨ (Even n ∧ 0 < H) →
    ∃ t₀ ∈ Ioo (-T) T, t₀ ≠ 0 ∧ H ≠ 0 ∧ IsLeast {s : ℝ | P.α n*s^n = -e*H} t₀ ∧
      ∃ t, P.Touch n δ T e t ∧
        |t/t₀ - 1 - P.logR n e t₀ / ((n:ℝ)*H)| ≤ C*(t₀/H)^2)
/-- Polynomial at the ζ scale without the constant height. -/
def critical (n : ℕ) (z : ℝ) := P.α n * z^n + P.transport P.b * z
/-- Small logarithmic heights on bounded z intervals. -/
def SmallLaw (n : ℕ) (δ T e L C : ℝ) :=
  let w := zeta n e
  w*L ≤ T ∧ (∀ t, P.Zero n δ T e t → |t| ≤ C*w) ∧
  ∀ z ∈ Icc (-L) L, |P.f n δ e (w*z)/(e*w) - P.critical n z - P.H δ e/w| ≤ C*w
/-- Approximation only of the threshold. The exact test remains EvenTest. -/
def ThresholdLaw (n : ℕ) (T e C : ℝ) :=
  ∃ z, IsGreatest (Set.range (P.critical n)) (P.critical n z) ∧
    |P.threshold n T e/zeta n e + P.critical n z| ≤ C*zeta n e
end Contact

/-- Theorem 8.2, all three clauses and the physical direction and time. -/
def ContactSpec : Prop :=
  ∀ d n : ℕ, ∀ P : Contact d, P.Regular n → P.Controlled → ∀ δ > 0, Small fun T =>
    P.Coordinate n T (P.X n) ∧
    (∃ C > 0, ∃ ξ > 0, ∀ tol > 0, Small fun e =>
      P.Decision n δ T e C ξ tol ∧ P.Localization n δ T e C) ∧
    (∀ L > 0, ∃ C > 0, Small fun e => P.Rescaling n δ T e L C ∧ P.Bands n δ e L C) ∧
    (∀ β > 0, ∃ r > 0, ∃ C > 0, Small fun e => P.SimpleTransfer n δ T e β r C) ∧
    (∃ C > 0, ∀ E, P.Large n δ E → Small fun e => e ∈ E → P.LargeLaw n δ T e C) ∧
    (∀ M > 0, ∀ L > 0, ∃ C > 0, Small fun e =>
      |P.H δ e| ≤ M*zeta n e → P.SmallLaw n δ T e L C) ∧
    (Even n → ∃ C > 0, Small fun e => P.ThresholdLaw n T e C)

/-! The following are the only intentional holes in this module. -/

/-- Lemma 8.1 and (8.1)–(8.6). Unproved statement for review. -/
theorem linearHeight : HeightSpec := by sorry

/-- Theorem 8.2. Unproved statement for review. -/
theorem linearContact : ContactSpec := by sorry

end ReturnLaws
end
