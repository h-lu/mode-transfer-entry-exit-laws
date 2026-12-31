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
/-- Sign, including zero. -/
def sgn (a : ℝ) : ℝ := Real.sign a
/-- Symmetric two-sided comparison with a shared positive constant. -/
def Comparable (C x y : ℝ) := 0 < y ∧ y ≤ C*x ∧ x ≤ C*y
/-- Regularity on an open neighborhood. Values outside it play no role. -/
def SmoothNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E) : Prop :=
  ∃ U, IsOpen U ∧ s ⊆ U ∧ ContDiffOn ℝ ∞ f U
/-- All subintervals of a closed real interval, including points. -/
def OnPairs (a b : ℝ) (P : ℝ → ℝ → Prop) := ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, P s t
/-- A real Euclidean column. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- A matrix with its Euclidean operator norm and composition product. -/
abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n
/-- Real linear row. -/
abbrev Row (n : ℕ) := Vec n →L[ℝ] ℝ

section
variable {n : ℕ}
/-- Standard basis vector. -/
def axis (i : Fin n) : Vec n := EuclideanSpace.single i 1
/-- Ordinary matrix in the orthonormal basis. -/
def mat (A : Op n) : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A
/-- Linear map associated with an array of entries. -/
def op (f : Fin n → Fin n → ℝ) : Op n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Matrix.of f)
/-- Outer product of a column and a row. -/
def outer (v : Vec n) (l : Row n) : Op n := l.smulRight v
/-- A matrix and a two-sided inverse. -/
def InversePair (A B : Op n) := A * B = 1 ∧ B * A = 1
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
/-- A transverse outward hit. -/
def Outward (y : ℝ → E) (x : ℝ) := 0 < deriv (fun t => ‖y t‖) x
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

/-! ## The bounded frames of (4.1) -/

/-- A moving basis, with its two-sided inverse. -/
structure Frame (n : ℕ) where
  R : ℝ → Op n
  L : ℝ → Op n

namespace Frame
variable {n : ℕ} (F : Frame n)
/-- Change of basis on a closed interval. The connection term is included in D. -/
def Presents (A D : ℝ → Op n) (a b e M : ℝ) :=
  ContinuousOn A (Icc a b) ∧ ContinuousOn F.L (Icc a b) ∧ ∀ x ∈ Icc a b,
    InversePair (F.R x) (F.L x) ∧ ‖F.R x‖ ≤ M ∧ ‖F.L x‖ ≤ M ∧
    HasDerivWithinAt F.R ((1/e) • (A x * F.R x - F.R x * D x)) (Icc a b) x
/-- Physical propagation with both conversions included. -/
def Conversion (D : ℝ → Op n) (lmax : ℝ → ℝ) (a b e : ℝ) :=
  ∀ A M, F.Presents A D a b e M → Evolves A e a b ∧ OnPairs a b fun s t =>
    normEvol A lmax e t s = F.R t * normEvol D lmax e t s * F.L s
end Frame

/-- Blocks are the nonempty fibers of a fixed coordinate labeling. -/
structure Blocks (n k : ℕ) where
  label : Fin n → Fin k
  rate : Fin k → ℝ → ℝ
  J : ℝ → Op n
  B : ℝ → Op n

namespace Blocks
variable {n k : ℕ} (D : Blocks n k)
/-- Projection onto the i-th block, in the ambient frame. -/
def pr (i : Fin k) := op fun a b => if a = b ∧ D.label a = i then 1 else 0
/-- Frame coefficient from (4.1). -/
def A (e x : ℝ) :=
  (∑ i, D.rate i x • D.pr i) + D.J x + e • D.B x
/-- Current maximum rate. -/
def topRate (x : ℝ) : ℝ := sSup (Set.range fun i => D.rate i x)
/-- Gap relative to the current maximum. -/
def gap (i : Fin k) (x : ℝ) := D.topRate x - D.rate i x
/-- Propagator in the moving frame after removing maximum growth. -/
def V (e : ℝ) := normEvol (D.A e) D.topRate e
/-- Isolated rotation with its full diagonal correction. -/
def isolated (e : ℝ) (i : Fin k) (x : ℝ) := D.pr i * (D.J x + e • D.B x) * D.pr i
/-- Isolated evolution, extended by zero on other blocks. -/
def P (e : ℝ) (i : Fin k) (t s : ℝ) := evol (D.isolated e i) e t s * D.pr i
/-- The loss factor in Construction 4.1. -/
def U (e : ℝ) (i : Fin k) (t s : ℝ) :=
  Real.exp (-(∫ x in s..t, D.gap i x)/e) • D.P e i t s
/-- The single-switch integrated deficit (4.3). -/
def loss (i j : Fin k) (s x t : ℝ) :=
  (∫ y in s..x, D.gap i y) + ∫ y in x..t, D.gap j y
end Blocks

/-! ## Chronological block paths, Construction 4.1 -/
namespace Blocks
variable {n k : ℕ} (D : Blocks n k)
/-- Integrate over the ordered simplex, inserting the test on the full product before integrating.
Each recursion removes the last jump. U already projects onto both endpoint blocks. -/
def ordered {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e s : ℝ) : (p : ℕ) → (Fin (p+1) → Fin k) → ℝ → (Op n → E) → E
  | 0, f, t, test => test (D.U e (f 0) t s)
  | p+1, f, t, test => ∫ x in s..t,
      ordered e s p (fun i => f i.castSucc) x
        (fun Y => test (D.U e (f (Fin.last (p+1))) t x * D.B x * Y))
/-- The p-change coefficient, including the no-change term p = 0. -/
def M (e : ℝ) (p : ℕ) (t s : ℝ) : Op n :=
  ∑ f : Fin (p+1) → Fin k, if ∀ i : Fin p, f i.castSucc ≠ f i.succ
    then D.ordered e s p f t id else 0
/-- Norm inside each ordered integral, followed by the sum over paths. -/
def mass (e : ℝ) (p : ℕ) (t s : ℝ) : ℝ :=
  ∑ f : Fin (p+1) → Fin k, if ∀ i : Fin p, f i.castSucc ≠ f i.succ
    then D.ordered e s p f t norm else 0
/-- Partial sum through N. -/
def partialSum (e : ℝ) (N : ℕ) (t s : ℝ) := ∑ p ∈ Finset.range (N+1), D.M e p t s
/-- Remainder relative to the actual evolution. -/
def tail (e : ℝ) (N : ℕ) (t s : ℝ) := D.V e t s - D.partialSum e N t s
/-- Full series, including absolute convergence of the integrals and all endpoint conversions. -/
def Series (a b e : ℝ) :=
  Evolves (D.A e) e a b ∧ (∀ i, Evolves (D.isolated e i) e a b) ∧
  (∀ L > 0, (∀ x ∈ Icc a b, ‖D.B x‖ ≤ L) → OnPairs a b fun s t =>
    ∀ i, ‖D.P e i t s‖ ≤ Real.exp (L*(t-s))) ∧
  (OnPairs a b fun s t => ∀ x ∈ Icc s t, ∀ i j, i ≠ j →
    D.U e j t x * D.B x * D.U e i x s =
      Real.exp (-D.loss i j s x t/e) • (D.P e j t x * D.B x * D.P e i x s)) ∧
  (∀ F : Frame n, F.Conversion (D.A e) D.topRate a b e) ∧
  (OnPairs a b fun s t => HasSum (fun p => D.M e p t s) (D.V e t s) ∧
    Summable (fun p => D.mass e p t s) ∧ ∀ p,
      ‖D.M e p t s‖ ≤ D.mass e p t s ∧ D.V e t s = D.partialSum e p t s + D.tail e p t s)
end Blocks

/-! ## The three coupled modes, §4.4 -/
namespace Triple
/-- Initial and terminal tests. Index 0 is the first coordinate. -/
def input := axis (0 : Fin 3)
/-- Leading unit output coordinate. -/
def output := axis (2 : Fin 3)
/-- Constant real coupling with no diagonal corrections. -/
def Coupled (B : Op 3) := ∀ i, mat B i i = 0
/-- Coefficient in (4.9), written in three scalar blocks. -/
def system (B : Op 3) (d : ℝ) : Blocks 3 3 where
  label := id
  rate := fun i x => x + if i = 0 then -(x+1) else if i = 1 then d else x+1
  J := fun _ => 0
  B := fun _ => B
/-- Current integrated maximum from −2. -/
def S (d x : ℝ) := ∫ t in (-2 : ℝ)..x, (system 0 d).topRate t
/-- The zero after initial contraction. -/
def b (d : ℝ) := (Real.sqrt (5-4*(max d 0)^2)-1)/2
/-- Projection over the entire passage. -/
def D (B : Op 3) (v e d : ℝ) := ((system B d).V e v (-2) input) 2
/-- Two-jump factor. -/
def P (B : Op 3) := mat B 2 1 * mat B 1 0
/-- Standard normal CDF with variance one. -/
def cdf (x : ℝ) :=
  (∫ t in Iic x, Real.exp (-(t^2)/2)) / Real.sqrt (2*Real.pi)
/-- z in Proposition 4.4. -/
def z (e d : ℝ) := d/Real.sqrt e
/-- Transition parameter. -/
def q (e d : ℝ) := z e d ^ 2 - logScale e/2
/-- Nominal transition zero. -/
def q₀ (B : Op 3) := Real.log |mat B 2 0 / (2*Real.sqrt Real.pi*P B)|
/-- The Gaussian tail and both three-jump corrections. -/
def G (B : Op 3) (t : ℝ) :=
  Real.pi * mat B 2 0 * (mat B 1 0 * mat B 0 1 + mat B 2 1 * mat B 1 2) -
    Real.sqrt Real.pi * P B * Real.exp (-t)
/-- Direct transfer term of (4.10). -/
def directTerm (B : Op 3) (e d : ℝ) :=
  Real.sqrt Real.pi * Real.sqrt e * mat B 2 0 * Real.exp (-((max d 0)^2)/e)
/-- Two-jump transfer term with the ordering probability. -/
def viaMiddle (B : Op 3) (e d : ℝ) :=
  2*Real.pi*e*P B * Real.exp ((max (-d) 0)^2/e) * cdf (Real.sqrt 2*z e d)
/-- Sum with signs retained. -/
def coarse (B : Op 3) (e d : ℝ) := directTerm B e d + viaMiddle B e d
/-- Comparison of the two displayed terms, before any assertion about their sum. -/
def Transition (B : Op 3) :=
  cdf 0 = 1/2 ∧ (∀ d > 0, Tendsto (fun e => cdf (Real.sqrt 2*z e d)) (𝓝[>] 0) (𝓝 1)) ∧
  (mat B 2 0 ≠ 0 → P B ≠ 0 → ∀ d : ℝ → ℝ, (Small fun e => d e ∈ Ioc (0 : ℝ) (1/4)) →
    ((∃ C > 0, Small fun e => Comparable C (|directTerm B e (d e)|) (|viaMiddle B e (d e)|)) ↔
      ∃ L > 0, Small fun e => |q e (d e)| ≤ L))
/-- Approximation of D/ε in the transition window. -/
def fine (B : Op 3) (e d : ℝ) :=
  Real.sqrt Real.pi * mat B 2 0 * Real.exp (-q e d) + 2*Real.pi*P B +
    Real.sqrt e/z e d * G B (q e d)
/-- Positive-d zero inside a given compact q interval. -/
def Zero (B : Op 3) (v e l r d : ℝ) :=
  d ∈ Ioc (0 : ℝ) (1/4) ∧ q e d ∈ Icc l r ∧ D B v e d = 0
/-- Proposition 4.4, including uniqueness and the correction to the zero. -/
def TransferSpec : Prop :=
  ∀ (B : Op 3) (v : ℝ), Coupled B → b 0 < v → v ≤ 0.64 →
    Transition B ∧
    (∃ C > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 →
      (system B d).Series (-2) v e ∧ S d (b d) = 0 ∧
      |D B v e d - coarse B e d| ≤ C * (Real.sqrt e)^3 * logScale e) ∧
    (∀ Q > 0, ∃ C > 0, Small fun e => ∀ d ∈ Ioc (0 : ℝ) (1/4), |q e d| ≤ Q →
      |D B v e d/e - fine B e d| ≤ C * Real.sqrt e / (z e d)^3) ∧
    (mat B 2 0 * P B < 0 → ∀ l r, l < q₀ B → q₀ B < r →
      ∃ C > 0, Small fun e => ∃ d, Zero B v e l r d ∧ (∀ f, Zero B v e l r f → f = d) ∧
        |q e d - q₀ B + Real.sqrt e * G B (q₀ B)/(2*Real.pi*P B*z e d)| ≤
          C * Real.sqrt e / (z e d)^3)
end Triple

namespace Triple
/-- Fixed terminal entrance used for testing the cancellation. -/
def u : ℝ := 0.55
/-- Physical trajectory as a function of x. -/
def y (B : Op 3) (δ e d x : ℝ) := δ • evol ((system B d).A e) e x (-2) input
/-- Physical time from entry. -/
def elapsed (e x : ℝ) := ∫ _ in (-2 : ℝ)..x, 1/e
/-- Denominator of the terminal projection quotient (2.19). -/
def den (B : Op 3) (v e d : ℝ) := ((system B d).V e v u output) 2
/-- Top amplitude, with the terminal test made at v itself. -/
def amp (B : Op 3) (v δ e d : ℝ) := δ * D B v e d / den B v e d
/-- Complementary data at u continued to a vanishing leading component at v. -/
def reference (B : Op 3) (v δ e d x : ℝ) :=
  evol ((system B d).A e) e x u
    (y B δ e d u - (Real.exp (S d u/e)*amp B v δ e d) • output)
/-- The linear mixed test, physical clock, terminal restriction and strict entry. -/
def Actual (B : Op 3) (v δ e d C ξ : ℝ) :=
  let Y := y B δ e d
  let Z := reference B v δ e d
  let A := (system B d).A e
  Evolves A e (-2) v ∧ Y (-2) = δ • input ∧ Enters Y (-2) δ ∧ Inside Y δ (-2) u ∧
  (∀ x ∈ Icc (-2) v, HasDerivAt Y ((1/e) • A x (Y x)) x ∧
    elapsed e x = (x+2)/e ∧ HasDerivAt (elapsed e) (1/e) x) ∧
  den B v e d ≠ 0 ∧ |den B v e d - 1| ≤ C*e ∧ Z v 2 = 0 ∧
  Z u 0 = Y u 0 ∧ Z u 1 = Y u 1 ∧ amp B v δ e d = Real.exp (-S d u/e)*(Y u 2 - Z u 2) ∧
  ∀ x ∈ Icc u v, HasDerivAt Z ((1/e) • A x (Z x)) x ∧ ‖Z x‖ ≤ C*Real.exp (-ξ/e)
/-- Parameter choices are functions of every sufficiently small ε. -/
def Tuning (d : ℝ → ℝ) :=
  Tendsto d (𝓝[>] 0) (𝓝 0) ∧ (Small fun e => d e ∈ Ioc (0 : ℝ) (1/4))
/-- Corollary 4.5. Power accuracy, exact cancellation, and all limiting hits below v. -/
def HitSpec : Prop :=
  ∀ (B : Op 3) (v : ℝ), Coupled B → b 0 < v → v ≤ 0.64 → ∀ δ > 0,
    (∃ C > 0, ∃ ξ > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 → Actual B v δ e d C ξ ∧
      (D B v e d = 0 → amp B v δ e d = 0 ∧ Inside (y B δ e d) δ (-2) v)) ∧
    (∀ M : ℝ, 0 < M → ∃ C > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 → e^M ≤ |D B v e d| →
      ∃ x ∈ Ioc u v, First (y B δ e d) δ (-2) x ∧ Outward (y B δ e d) x ∧
        |S d x + e*Real.log (|D B v e d|)| ≤ C*e^2 ∧ elapsed e x = (x+2)/e ∧
        ‖δ⁻¹ • y B δ e d x - sgn (D B v e d) • output‖ ≤ C*e) ∧
    (mat B 2 0 * P B < 0 →
      (∃ d, Tuning d ∧ (Small fun e => D B v e (d e) = 0 ∧ amp B v δ e (d e) = 0 ∧
        Inside (y B δ e (d e)) δ (-2) v)) ∧
      ∀ b' ∈ Ico (b 0) v, ∃ d x, Tuning d ∧ Tendsto x (𝓝[>] 0) (𝓝 b') ∧
        (Small fun e => x e ∈ Ioc u v ∧ First (y B δ e (d e)) δ (-2) (x e) ∧
          Outward (y B δ e (d e)) (x e) ∧
          (b 0 < b' → |amp B v δ e (d e)| * Real.exp (S (d e) b'/e) = 1)))
end Triple

/-! The following are the only intentional holes in this module. -/

/-- Proposition 4.4. Unproved statement for review. -/
theorem tripleTransfer : Triple.TransferSpec := by sorry

/-- Corollary 4.5. Unproved statement for review. -/
theorem tripleHit : Triple.HitSpec := by sorry

end ReturnLaws
end
