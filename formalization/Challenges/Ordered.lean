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
/-- Uniform data bound at one value of ε. No regularity in ε is required. -/
def Bounded (a b M L : ℝ) : Prop :=
  0 < k ∧ Function.Surjective D.label ∧ ContinuousOn D.J (Icc a b) ∧ ContinuousOn D.B (Icc a b) ∧
  (∀ i, ContinuousOn (D.rate i) (Icc a b) ∧ ∀ x ∈ Icc a b, |D.rate i x| ≤ M) ∧
  ∀ x ∈ Icc a b, ‖D.J x‖ ≤ L ∧ ‖D.B x‖ ≤ L ∧ ∀ i j,
    mat (D.J x) i j = -mat (D.J x) j i ∧ (D.label i ≠ D.label j → mat (D.J x) i j = 0)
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
/-- One upper scale controls both norms and the geometric remainder. -/
def Bounds (a b e C factor : ℝ) (scale : ℕ → ℝ) (tailRequired : Prop) :=
  OnPairs a b fun s t => ∀ p : ℕ,
    D.mass e p t s ≤ C^(p+1) * scale p ∧
    (tailRequired → ‖D.tail e p t s‖ ≤ factor*C^(p+2) * scale (p+1))
end Blocks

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

/-- Equation (4.6), with one more bounded derivative. The witness j can depend on x and the pair. -/
def Blocks.FiniteType {n k : ℕ} (D : Blocks n k) (r : ℕ) (a b M c : ℝ) :=
  (∀ i, CBound (r+1) a b M (D.rate i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ Icc a b, ∃ l ≤ r,
    c ≤ |iteratedDerivWithin l (D.rate i - D.rate j) (Icc a b) x|
/-- Finite-order crossing length H. -/
def lengthScale (r : ℕ) (e : ℝ) := e ^ (1 / ((r : ℝ)+1))
/-- The logarithmic correction is paid once per pair of changes, only for r = 1. -/
def jumpScale (r : ℕ) (e : ℝ) (p : ℕ) :=
  lengthScale r e ^ p * (if r = 1 then logScale e else 1) ^ (p/2)
/-- Theorem 4.3 with the actual fixed-interval sharpness example from Appendix B.2. -/
def OrderedSpec : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∀ n k : ℕ, ∀ a b : ℝ, a < b → ∀ M > 0, ∀ c > 0,
      ∃ C > 0, Small fun e => ∀ D : Blocks n k, D.Bounded a b M M → D.FiniteType r a b M c →
        D.Series a b e ∧ D.Bounds a b e C 2 (jumpScale r e) True) ∧
    let D := excursion (fun x => (-x)^r)
    (∃ M > 0, ∃ c > 0, D.Bounded (-1) 0 M M ∧ D.FiniteType r (-1) 0 M c) ∧
      ∀ p : ℕ, ∃ c > 0, Small fun e =>
        c * jumpScale r e p ≤ ‖D.M e p 0 (-1)‖ ∧
        c * jumpScale r e (p+1) ≤ ‖D.tail e p 0 (-1)‖

/-! ## Width and excursion area from the actual integrated gaps -/

/-- Maximum length at integrated deficit at most ε. -/
def width (a b e : ℝ) (g : ℝ → ℝ) :=
  sSup {l : ℝ | ∃ s ∈ Icc a b, ∃ t ∈ Icc s b, l = t-s ∧ (∫ x in s..t, g x) ≤ e}
/-- Integral over pairs s < t. The diagonal has zero measure. -/
def area (a b e : ℝ) (g : ℝ → ℝ) :=
  ∫ s in a..b, ∫ t in s..b, Real.exp (-(∫ x in s..t, g x)/e)
/-- Paired and unpaired orders from Proposition 4.2. -/
def widthScale (w B : ℝ) (p : ℕ) := w^(p%2) * B^(p/2)
/-- A partition with a chosen leader on each piece. -/
structure Leaders (k h : ℕ) where
  lo : Fin h → ℝ
  hi : Fin h → ℝ
  lead : Fin h → Fin k

namespace Leaders
variable {n k h : ℕ} (T : Leaders k h) (D : Blocks n k)
/-- Nondegenerate closed pieces with disjoint interiors, allowing ties. -/
def Valid (a b : ℝ) :=
  (∀ i, a ≤ T.lo i ∧ T.lo i < T.hi i ∧ T.hi i ≤ b ∧
    ∀ x ∈ Icc (T.lo i) (T.hi i), D.rate (T.lead i) x = D.topRate x) ∧
  (∀ i j, i ≠ j → Disjoint (Ioo (T.lo i) (T.hi i)) (Ioo (T.lo j) (T.hi j))) ∧
  ∀ x ∈ Icc a b, ∃ i, x ∈ Icc (T.lo i) (T.hi i)
/-- Minimum over all nonleader blocks, even if the second block changes. -/
def g (i : Fin h) (x : ℝ) := sInf {z : ℝ | ∃ j, j ≠ T.lead i ∧ z = D.gap j x}
/-- Largest width of a piece. -/
def w (e : ℝ) := sSup (Set.range fun i => width (T.lo i) (T.hi i) e (T.g D i))
/-- Largest excursion area of a piece. -/
def Bstar (e : ℝ) := sSup (Set.range fun i => area (T.lo i) (T.hi i) e (T.g D i))
end Leaders

/-- Uniform one-change test with a single leader and prescribed nonnegative gap.
The bound on the rotations and couplings is arbitrary and positive. -/
def OneChange (n : ℕ) (a b M L : ℝ) (g : ℝ → ℝ → ℝ) :=
  ∀ tol > 0, Small fun e => ∀ D : Blocks n 2, D.Bounded a b M L →
    (∀ x ∈ Icc a b, D.rate 0 x - D.rate 1 x = g e x) →
      OnPairs a b fun s t => ‖D.M e 1 t s‖ < tol
/-- Sharpness for the prescribed gap in a single interval. -/
def ExcursionSharp (a b : ℝ) :=
  ∀ p : ℕ, ∃ c > 0, ∀ e > 0, ∀ g : ℝ → ℝ,
    ContinuousOn g (Icc a b) → (∀ x ∈ Icc a b, 0 ≤ g x) →
    let h := widthScale (width a b e g) (area a b e g)
    let D := excursion g
    (∃ s ∈ Icc a b, ∃ t ∈ Icc s b, c*h p ≤ ‖D.M e p t s‖) ∧
    (∃ s ∈ Icc a b, ∃ t ∈ Icc s b, c*h (p+1) ≤ ‖D.tail e p t s‖)
/-- Proposition 4.2. h may vary up to the fixed bound H. -/
def WidthSpec : Prop :=
  ∀ a b : ℝ, a < b →
    (∀ n k H : ℕ, 2 ≤ k → ∀ M > 0, ∃ C > 0, ∃ w₀ > 0, ∀ e > 0,
      ∀ D : Blocks n k, D.Bounded a b M M →
      ∀ h ≤ H, ∀ T : Leaders k h, T.Valid D a b →
        let w := T.w D e
        let B := T.Bstar D e
        w^2/(2*Real.exp 1) ≤ B ∧ B ≤ C*w ∧ D.Series a b e ∧
          D.Bounds a b e C 1 (widthScale w B) (w < w₀)) ∧
    ExcursionSharp a b ∧
    ∀ n : ℕ, 2 ≤ n → ∀ M > 0, ∀ L > 0, ∀ g : ℝ → ℝ → ℝ,
      (Small fun e => ContinuousOn (g e) (Icc a b) ∧ ∀ x ∈ Icc a b, g e x ∈ Icc 0 M) →
        (Tendsto (fun e => width a b e (g e)) (𝓝[>] 0) (𝓝 0) ↔ OneChange n a b M L g)

/-- Width for two prescribed gaps, maximized over distinct blocks. No partition is used. -/
def pairWidth {k : ℕ} (a b e : ℝ) (r : Fin k → ℝ → ℝ) :=
  let g := fun i x => sSup (Set.range fun j => r j x) - r i x
  sSup {w : ℝ | ∃ i j, i ≠ j ∧ w = width a b e (g i + g j)}
/-- Criterion (4.5) for arbitrarily many changes of leader, including necessity and sharpness. -/
def ManySpec : Prop :=
  (∀ n k : ℕ, 2 ≤ k → ∀ a b : ℝ, a < b → ∀ M > 0, ∀ L > 0,
    (∃ C > 0, ∀ e > 0, ∀ D : Blocks n k, D.Bounded a b M L →
      let W := pairWidth a b e D.rate
      D.Series a b e ∧ OnPairs a b fun s t => ∀ p : ℕ,
        ‖D.M e p t s‖ ≤ C^(p+1) * W^((p+1)/2) / ((p/2).factorial : ℝ)) ∧
    ∀ f : Fin n → Fin k, Function.Surjective f → ∀ r : ℝ → Fin k → ℝ → ℝ,
      (Small fun e => ∀ i, ContinuousOn (r e i) (Icc a b) ∧ ∀ x ∈ Icc a b, |r e i x| ≤ M) →
      (Tendsto (fun e => pairWidth a b e (r e)) (𝓝[>] 0) (𝓝 0) ↔
        ∀ tol > 0, Small fun e => ∀ D : Blocks n k,
          D.label = f → D.rate = r e → D.Bounded a b M L →
            OnPairs a b fun s t => ‖D.V e t s - D.M e 0 t s‖ < tol)) ∧
  ∀ p : ℕ, ∃ c > 0, ∀ e > 0, ∀ W ∈ Icc e (1/2 : ℝ),
    let D := excursion (fun _ => e/W)
    pairWidth 0 1 e D.rate = W ∧
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc s 1, c*W^((p+1)/2) ≤ ‖D.M e p t s‖

/-! The following are the only intentional holes in this module. -/

/-- Proposition 4.2 and its two-block criterion. Unproved statement for review. -/
theorem leaderWidth : WidthSpec := by sorry

/-- Equation (4.5) and the adjacent criterion. Unproved statement for review. -/
theorem manyMeetings : ManySpec := by sorry

/-- Theorem 4.3 including sharpness. Unproved statement for review. -/
theorem orderedPaths : OrderedSpec := by sorry

end ReturnLaws
end
