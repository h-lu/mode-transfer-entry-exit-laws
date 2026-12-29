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
/-- All eigenvalues of a lower group lie strictly to the left. Empty is allowed. -/
def Below (A : Op n) (l : ℝ) := ∀ z : ℂ, (cp A).eval z = 0 → z.re < l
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
/-- Finite evaluation through degree j inclusive. -/
def trunc (j : ℕ) (f : ℕ → E) (e : ℝ) := ∑ i ∈ Finset.range (j+1), e^i • f i
end

/-! ## Full-frame reductions, (3.5)–(3.6) -/
section
variable {n : ℕ}
/-- Coordinate row in a Euclidean space. -/
def coordinate (i : Fin n) : Row n := EuclideanSpace.proj i
/-- Rectangular matrix formed by one column times a coordinate row. -/
def elementary {d : ℕ} (i : Fin n) (j : Fin d) : Vec d →L[ℝ] Vec n :=
  (coordinate j).smulRight (axis i)
/-- Insert d coordinates starting at index offset and zero all the others. -/
def insertAt (n d offset : ℕ) : Vec d →L[ℝ] Vec n :=
  ∑ i : Fin d, ∑ j : Fin n,
    if i.val + offset = j.val then elementary j i else 0
/-- Extract d coordinates starting at index offset. -/
def extractAt (d n offset : ℕ) : Vec n →L[ℝ] Vec d :=
  ∑ i : Fin d, ∑ j : Fin n,
    if i.val + offset = j.val then elementary i j else 0
/-- Top group matrix in the split coordinates. -/
def groupBlock (g : ℕ) (A : Op n) :=
  ((extractAt g n 0).comp A).comp (insertAt n g 0)
/-- Complementary group of dimension n−g, including the zero-dimensional case. -/
def lowerBlock (g : ℕ) (A : Op n) :=
  ((extractAt (n-g) n g).comp A).comp (insertAt n (n-g) g)
/-- Top coordinate projection acting in the full space. -/
def headProj (n g : ℕ) : Op n := (insertAt n g 0).comp (extractAt g n 0)
/-- A block diagonal matrix retaining only the top and lower diagonal blocks. -/
def blockPart (g : ℕ) (A : Op n) :=
  let p := headProj n g
  p * A * p + (1-p) * A * (1-p)
/-- Strict separation in real part across the split. -/
def Separated (g : ℕ) (A : Op n) :=
  ∀ z : ℂ, (cp (groupBlock g A)).eval z = 0 → Below (lowerBlock g A) z.re
/-- An off-diagonal correction solving the Sylvester equations. -/
def Sylvester (g : ℕ) (H U X : Op n) :=
  let W := U + H*X - X*H
  blockPart g X = 0 ∧ blockPart g W = W
/-- The order-j correction is a solution of a finite linear system, checked in Reduction. -/
def syl (g : ℕ) (H U : Op n) := Classical.epsilon (Sylvester g H U)
/-- Actual new coefficient including the moving-frame term. -/
def moved (A R : ℝ → Op n) (e x : ℝ) :=
  (R x).inverse * (A x * R x - e • deriv R x)
end

namespace Reduction
variable {n : ℕ} (g : ℕ) (A : ℝ → ℝ → Op n) (R : ℝ → Op n)
/-- Successive changes by I + e^j X_j. The initial basis contains both blocks. -/
def basis : ℕ → ℝ → ℝ → Op n
  | 0, _, x => R x
  | j+1, e, x =>
    let T := basis j
    let W := fun t => moved (A t) (T t) t x
    T e x * (1 + e^(j+1) • syl g (W 0) (coeff (j+1) W))
/-- Exact transformed generator at step J, with the remainder retained. -/
def full (J : ℕ) (e x : ℝ) := moved (A e) (basis g A R J e) e x
/-- Coefficient in the upper block at fixed reduction order J. -/
def term (J i : ℕ) (x : ℝ) := groupBlock g (coeff i (fun t => full g A R J t x))
/-- Reduced upper polynomial, evaluated also at e = 0. -/
def polynomial (J : ℕ) (e x : ℝ) := trunc J (fun i => term g A R J i x) e
/-- Validity of the construction. No estimate on transmission occurs in these tests. -/
def Valid (J : ℕ) (a b r : ℝ) :=
  (∀ j ≤ J,
    SmoothNear (fun p : ℝ × ℝ => basis g A R j p.1 p.2) (Icc 0 r ×ˢ Icc a b) ∧
    ∀ x ∈ Icc a b,
      (∀ t ∈ Icc 0 r, let T := basis g A R j t x
        InversePair T T.inverse) ∧
      ∀ i ≤ j, let U := coeff i (fun t => full g A R j t x)
        blockPart g U = U) ∧
  ∀ j < J, ∀ x ∈ Icc a b, let W := fun t => full g A R j t x
    let L := Sylvester g (W 0) (coeff (j+1) W)
    L (syl g (W 0) (coeff (j+1) W)) ∧ ∀ X, L X → X = syl g (W 0) (coeff (j+1) W)
end Reduction

/-! ## Graded systems and regular sections, Definition 6.1 -/

/-- n is the full dimension, g the size of the leading group, q the parameter dimension.
The basis R contains the complementary columns too. -/
structure Graded (n g q : ℕ) where
  A : Vec q → ℝ → ℝ → Op n
  R : Vec q → ℝ → Op n
  c : ℝ
  lc : ℝ
  lo : Fin g
  hi : Fin g
  level : Fin g → ℕ
  D₀ : ℝ → Op g
  U : ℝ → Op g

namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- The unperturbed full generator, in the order-zero basis. -/
def baseMat (ξ : Vec q) (x : ℝ) :=
  (G.R ξ x).inverse * G.A ξ 0 x * G.R ξ x
/-- Current unperturbed physical rate. -/
def lam (ξ : Vec q) (x : ℝ) := absc (G.A ξ 0 x)
/-- Group polynomial through order J at the current parameter. -/
def star (J : ℕ) (ξ : Vec q) := Reduction.polynomial g (G.A ξ) (G.R ξ) J
/-- The diagonal entries on the two distinguished lines. -/
def slope (i : Fin g) (x : ℝ) := mat (G.D₀ x) i i
/-- Simple extreme slopes with all other real parts strictly between them. -/
def Extremes (x : ℝ) :=
  G.slope G.lo x < G.slope G.hi x ∧
  Leader (G.D₀ x) (G.slope G.hi x) 0 ∧ Leader (-G.D₀ x) (-G.slope G.lo x) 0
/-- Geometry (6.2) only at ξ = 0. No diagonalizability of the middle block is required. -/
def Shape (x : ℝ) :=
  groupBlock g (G.baseMat 0 x) = G.lc • (1 : Op g) + (x-G.c) • G.D₀ x + G.U x ∧
  ∀ i j,
    (G.level i ≠ G.level j → mat (G.D₀ x) i j = 0) ∧
    ((i = G.lo ∨ i = G.hi) → i ≠ j → mat (G.D₀ x) i j = 0 ∧ mat (G.D₀ x) j i = 0) ∧
    (G.level j ≤ G.level i → mat (G.U x) i j = 0)
/-- Dimension, nilpotency, local frame and the pointwise slope tests at c. -/
def Levels (k : ℕ) (a b : ℝ) :=
  2 ≤ k ∧ g ≤ n ∧ G.c ∈ Ioo a b ∧ G.lo.val = 0 ∧ G.hi.val + 1 = g ∧
  G.level G.lo = 0 ∧ G.level G.hi = k-1 ∧ (∀ i, G.level i < k) ∧
  G.U G.c ^ (k-1) ≠ 0 ∧ G.Extremes G.c ∧ Separated g (G.baseMat 0 G.c) ∧
  SmoothNear G.D₀ (Icc a b) ∧ SmoothNear G.U (Icc a b) ∧
  SmoothNear (fun p : Vec q × ℝ × ℝ => G.A p.1 p.2.1 p.2.2) ({0} ×ˢ {0} ×ˢ Icc a b) ∧
  SmoothNear (fun p : Vec q × ℝ => G.R p.1 p.2) ({0} ×ˢ Icc a b) ∧
  (∀ x ∈ Icc a b, G.Shape x) ∧
  ∃ r > 0, ∀ ξ ∈ Metric.ball (0 : Vec q) r, ∀ x ∈ Icc a b,
    InversePair (G.R ξ x) (G.R ξ x).inverse ∧ blockPart g (G.baseMat ξ x) = G.baseMat ξ x
/-- A short neighborhood on which the strict inequalities at the limiting parameter persist. -/
def Short (k : ℕ) (a b : ℝ) :=
  G.Levels k a b ∧ ∀ x ∈ Icc a b, G.Extremes x ∧ Separated g (G.baseMat 0 x)
/-- Sections range over two closed subintervals a fixed distance from c. -/
def Ends (a b h u v : ℝ) := u ∈ Icc a (G.c-h) ∧ v ∈ Icc (G.c+h) b
end Graded

/-- Degree of the polynomial reduction in §§6 and 7.4. -/
def gradeOrder (k : ℕ) := 6*(k+2)
/-- Local validity follows from the strict tests at c. -/
def LocalSpec : Prop :=
  ∀ n g q k : ℕ, ∀ G : Graded n g q, ∀ a b, G.Levels k a b →
    (∃ r > 0, G.Short k (G.c-r) (G.c+r)) ∧
    (G.Short k a b → ∀ J, ∃ r > 0, ∀ ξ ∈ Metric.ball (0 : Vec q) r,
      Reduction.Valid g (G.A ξ) (G.R ξ) J a b r)

/-- A right column and its dual left row. Normalization is specified at each use. -/
structure Line (g : ℕ) where
  r : Vec g
  l : Row g
deriving Inhabited

namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- Order-zero simple leading eigenline of the group at the current parameter. -/
def EndLine (ξ : Vec q) (x : ℝ) (p : Line g) :=
  let A := groupBlock g (G.baseMat ξ x)
  Leader A (G.lam ξ x) 0 ∧ EigenLine A (G.lam ξ x) p.r p.l ∧
    (if x < G.c then p.r G.lo = 1 else p.l (axis G.hi) = 1)
/-- Left and right tests in (6.11). -/
def ends (ξ : Vec q) (x : ℝ) := Classical.epsilon (G.EndLine ξ x)
/-- Validity of the two normalizations. -/
def Lines (ξ : Vec q) (u v : ℝ) :=
  G.EndLine ξ u (G.ends ξ u) ∧ G.EndLine ξ v (G.ends ξ v)
/-- Physical leading column at a section. -/
def column (ξ : Vec q) (x : ℝ) := G.R ξ x (insertAt n g 0 (G.ends ξ x).r)
/-- Physical left test at a section. -/
def row (ξ : Vec q) (x : ℝ) :=
  ((G.ends ξ x).l.comp (extractAt g n 0)).comp (G.R ξ x).inverse
/-- The rank-one map T* with normalized outer vectors in the original coordinates. -/
def Tstar (ξ : Vec q) (u v : ℝ) := outer (G.column ξ v) (G.row ξ u)
/-- Testing T* gives one. Testing the actual matrix gives D*. -/
def test (ξ : Vec q) (u v : ℝ) (V : Op n) := G.row ξ v (V (G.column ξ u))
end Graded

/-- Current physical and spatial scales and unfolding parameter. -/
structure Scale (q : ℕ) where
  e : ℝ
  α : ℝ
  ξ : Vec q

namespace Scale
variable {q : ℕ} (S : Scale q)
/-- Small parameter in the t variable. -/
def η := S.e/S.α^2
/-- Scaled time of a physical section. -/
def t (c x : ℝ) := (x-c)/S.α
/-- Unscaled coordinate. -/
def x (c t : ℝ) := c + S.α*t
end Scale

namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- Diagonal conjugation by level weights. -/
def weights (α : ℝ) := op fun i j => if i = j then α^(G.level i) else 0
/-- U(w,x) with only strictly level-raising column indices. -/
def upper (w x : ℝ) :=
  op fun i j => if G.level i < G.level j then
    w^(G.level j - G.level i - 1) * mat (G.U x) i j else 0
/-- Scaled polynomial retaining every term, e' = 0 or e' = ε at fixed α and ξ. -/
def F (J : ℕ) (S : Scale q) (e' t : ℝ) :=
  let D := G.weights S.α
  (1/S.α) • (D.inverse * (G.star J S.ξ e' (S.x G.c t) - G.lc • 1) * D)
/-- Abscissa of the current scaled matrix. -/
def f (J : ℕ) (S : Scale q) (e' t : ℝ) := absc (G.F J S e' t)
/-- The normalized full propagator for a supplied actual rate. -/
def V (S : Scale q) (rate : ℝ → ℝ) := normEvol (G.A S.ξ S.e) rate S.e
end Graded

/-! ## The moving scale and both abscissa polynomials, (6.4)–(6.7) -/
namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- The positive part of b_ij. A zero gives no summands. -/
def count (i j : Fin g) := 1 + G.level i - G.level j
/-- Spatial Taylor coefficient at c of A*(e',ξ) − A*(0,0). -/
def perturb (J : ℕ) (ξ : Vec q) (e' : ℝ) (i j : Fin g) (l : ℕ) :=
  iteratedDeriv l (fun x => mat (G.star J ξ e' x - G.star J 0 0 x) i j) G.c / (l.factorial : ℝ)
/-- Maximum in (6.4) over both parameter slices, including the ε-independent displacement. -/
def size (k : ℕ) (ζ : ℝ) (S : Scale q) :=
  max (max (S.e ^ ζ) ‖S.ξ‖) (sSup {d : ℝ | ∃ i j, ∃ l < G.count i j, ∃ e' ∈ ({0,S.e} : Set ℝ),
    d = |G.perturb (gradeOrder k) S.ξ e' i j l| ^ (1 / ((G.count i j - l : ℕ) : ℝ))})
/-- Fixed comparison bound, no continuity of α as a selection. -/
def ScaleOK (k : ℕ) (ζ L : ℝ) (S : Scale q) :=
  0 < S.e ∧ 0 < S.α ∧ Comparable L S.α (G.size k ζ S)
/-- Uniformity as (ε,ξ) tends to zero, including all the allowed α and all sections. -/
def Uniform (k : ℕ) (a b h ζ L : ℝ) (P : Scale q → ℝ → ℝ → Prop) :=
  ∃ r > 0, ∀ S, G.ScaleOK k ζ L S → S.e < r → ‖S.ξ‖ < r →
    ∀ u v, G.Ends a b h u v → P S u v
/-- Each scaled summand with q = b_ij − l. -/
def monomial (S : Scale q) (t : ℝ) (i j : Fin g) (l : ℕ) :=
  t^l / S.α^(G.count i j - l)
/-- P₀ includes every positive q. -/
def P₀ (k : ℕ) (S : Scale q) (t : ℝ) :=
  t • G.D₀ G.c + G.upper 0 G.c + op (fun i j =>
    ∑ l ∈ Finset.range (G.count i j),
      G.monomial S t i j l * G.perturb (gradeOrder k) S.ξ 0 i j l)
/-- Only changes with q ≥ 3 are added for the whole-line integral. -/
def P₁ (k : ℕ) (S : Scale q) (t : ℝ) :=
  G.P₀ k S t + op (fun i j => ∑ l ∈ Finset.range (G.count i j),
    if 3 ≤ G.count i j - l then G.monomial S t i j l *
      (G.perturb (gradeOrder k) S.ξ S.e i j l - G.perturb (gradeOrder k) S.ξ 0 i j l) else 0)
/-- Integrand of the change of growth. -/
def density (k : ℕ) (S : Scale q) (t : ℝ) := absc (G.P₁ k S t) - absc (G.P₀ k S t)
/-- Current correction, with no scaled-gap hypothesis. -/
def change (k : ℕ) (S : Scale q) := ∫ t, G.density k S t
/-- Central allowance from (6.7). -/
def bump (g : ℕ) (R₀ C₀ η t : ℝ) : ℝ :=
  if |t| ≤ R₀ then C₀ * (η*logScale η) ^ (1/((g : ℝ)+1)) else 0
/-- Current normalization of Theorem 6.5. -/
def plusRate (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) (x : ℝ) :=
  let t := S.t G.c x
  G.lc + S.α * (G.f (gradeOrder k) S S.e t + bump g R₀ C₀ S.η t)
/-- Fully normalized matrix in the original coordinates. -/
def Vplus (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) := G.V S (G.plusRate k R₀ C₀ S)
end Graded

/-! ## Tail frames and the two exterior factors -/
namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- Signed integer exponent a_i − a_{j*}. -/
def power (t : ℝ) (i : Fin g) : ℤ :=
  (G.level i : ℤ) - G.level (if t < 0 then G.lo else G.hi)
/-- Additional conjugation on either tail. -/
def outerD (t : ℝ) := op fun i j => if i = j then |t| ^ G.power t i else 0
/-- Diagonal map D(x) from the tail to the group coordinates. -/
def tailD (S : Scale q) (x : ℝ) := G.weights S.α * G.outerD (S.t G.c x)
/-- Scaled H for either of the two slices in Lemma 6.3. -/
def H (k : ℕ) (S : Scale q) (e' t : ℝ) :=
  let D := G.outerD t
  (1/|t|) • (D.inverse * G.F (gradeOrder k) S e' t * D)
/-- Diagonal connection in the τ variable. -/
def connection (t : ℝ) :=
  op fun i j => if i = j then -sgn t * (G.power t i : ℝ) / |t|^2 else 0
/-- Unit column p and dual l, with the two different outward orientation conventions. -/
def Oriented (k : ℕ) (S : Scale q) (t : ℝ) (z : Line g) :=
  UnitLine (G.H k S S.e t) (G.f (gradeOrder k) S S.e t/|t|) z.r z.l ∧
  (if t < 0 then 0 < z.r G.lo else 0 < z.l (axis G.hi))
/-- The selected oriented line. -/
def line (k : ℕ) (S : Scale q) (t : ℝ) := Classical.epsilon (G.Oriented k S t)
/-- Uniform spectral and smoothness conclusions for the tails only. -/
def Tails (k : ℕ) (S : Scale q) (u v R₀ γ : ℝ) :=
  let tu := S.t G.c u
  let tv := S.t G.c v
  let T := Icc tu (-R₀) ∪ Icc R₀ tv
  tu < -R₀ ∧ R₀ < tv ∧
  SmoothNear (fun t => ((G.line k S t).r,(G.line k S t).l)) T ∧
  ∀ t ∈ T, G.Oriented k S t (G.line k S t) ∧
    ∀ e' ∈ ({0,S.e} : Set ℝ), Leader (G.H k S e' t) (G.f (gradeOrder k) S e' t/|t|) γ
/-- The transport integrand in dt. Here dτ = |t| dt. -/
def drift (k : ℕ) (S : Scale q) (t : ℝ) :=
  let p := fun x => (G.line k S x).r
  (G.line k S t).l (|t| • G.connection t (p t) - deriv p t)
/-- Both exterior tests and both exterior transport integrals, in increasing order. -/
def B (k : ℕ) (S : Scale q) (u v R : ℝ) :=
  let tu := S.t G.c u
  let tv := S.t G.c v
  let left := (G.line k S tu).l ((G.tailD S u).inverse (G.ends S.ξ u).r)
  let right := (G.ends S.ξ v).l (G.tailD S v (G.line k S tv).r) / S.α^(k-1)
  left * right * Real.exp ((∫ t in tu..(-R), G.drift k S t) + ∫ t in R..tv, G.drift k S t)
end Graded

/-! ## The full integral of Construction 6.4 -/
namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- Central dilation diag(D_α, I) in all n coordinates. -/
def centralD (α : ℝ) :=
  ((insertAt n g 0).comp (G.weights α)).comp (extractAt g n 0) + (1 - headProj n g)
/-- Constant stable part H_s. Only the lower block at (c,0,0) survives. -/
def stable (S : Scale q) :=
  let L := 1 - headProj n g
  (1/S.α) • (L * (G.baseMat 0 G.c - G.lc • 1) * L)
/-- Variable part after transformation, subtraction and scaling, including the full remainder. -/
def centralB (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) (t : ℝ) :=
  let x := S.x G.c t
  let A := Reduction.full g (G.A S.ξ) (G.R S.ξ) (gradeOrder k) S.e x
  let D := G.centralD S.α
  (1/S.α) • (D.inverse * (A - G.plusRate k R₀ C₀ S x • 1) * D) - G.stable S
/-- P(t,s) for the constant lower block. -/
def kernel (S : Scale q) (t s : ℝ) := NormedSpace.exp (((t-s)/S.η) • G.stable S)
/-- The finite repeated integral U_j, never replacing the current equation by its jet. -/
def iterate (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) : ℕ → ℝ → Op n
  | 0, t => G.kernel S t (-R)
  | j+1, t => (1/S.η) • ∫ s in (-R)..t,
      G.kernel S t s * G.centralB k R₀ C₀ S s * iterate k R₀ C₀ R S j s
/-- Scalar test with zero lower input and output coordinates, through N inclusive. -/
def C (k : ℕ) (R₀ C₀ R : ℝ) (S : Scale q) (N : ℕ) :=
  let sum := ∑ j ∈ Finset.range (N+1), G.iterate k R₀ C₀ R S j R
  let v := G.outerD (-R) (G.line k S (-R)).r
  (G.line k S R).l ((G.outerD R).inverse (groupBlock g sum v))
/-- Truncation at ceil(C_K/η) for a fixed accuracy request K. -/
def central (k : ℕ) (R₀ C₀ R CK : ℝ) (S : Scale q) :=
  G.C k R₀ C₀ R S ⌈CK/S.η⌉₊
/-- The tested entry without the factor α^(k−1). -/
def tested (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) (u v : ℝ) :=
  G.test S.ξ u v (G.Vplus k R₀ C₀ S v u) / S.α^(k-1)
/-- Reconstructed linear map for use also in the regular product. -/
def approx (k : ℕ) (R₀ C₀ R CK : ℝ) (S : Scale q) (u v : ℝ) :=
  (S.α^(k-1) * G.B k S u v R * G.central k R₀ C₀ R CK S) • G.Tstar S.ξ u v
end Graded

/-- Equation (6.16) applied after removal of the power of α. -/
def loss (η z : ℝ) : WithTop ℝ :=
  if z = 0 then ⊤ else ↑(-η*Real.log |z|)
/-- Finite representation of min(loss,K), including the exact zero. -/
def clipped (η z K : ℝ) :=
  if z = 0 then K else min (-η * Real.log |z|) K
/-- The scale exponent in Definition (6.4). -/
def ScaleRange (k : ℕ) (ζ L : ℝ) := 1/(k : ℝ) ≤ ζ ∧ ζ < 1/2 ∧ 1 ≤ L
/-- The two integrated estimates from (6.10). -/
def Growth (rate old : ℝ → ℝ) (u v α shift C tol : ℝ) :=
  IntervalIntegrable rate volume u v ∧
  |(∫ x in u..v, rate x - old x) - α^2*shift| ≤ tol*α^2 ∧
  (∫ x in u..v, |rate x - old x|) ≤ C*α^2

namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
/-- The uniform actions and both gapped tails of Lemma 6.3. -/
def ActionLaw (k : ℕ) (a b h ζ L R₀ : ℝ) :=
  (∃ γ > 0, G.Uniform k a b h ζ L fun S u v => G.Tails k S u v R₀ γ) ∧
  ∀ C₀ : ℝ, ∃ C > 0, ∀ tol > 0, G.Uniform k a b h ζ L fun S u v =>
    S.α < tol ∧ S.η ≤ C*S.e^(1-2*ζ) ∧ S.η < tol ∧
    Integrable (G.density k S) ∧ (∫ t, |G.density k S t|) ≤ C ∧
    Growth (G.plusRate k R₀ C₀ S) (G.lam S.ξ) u v S.α (G.change k S) C tol
/-- All-subinterval polynomial control and nonnegative lower limit of the untruncated loss. -/
def Bounded (k : ℕ) (a b h ζ L R₀ C₀ : ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ C > 0, ∀ tol : ℝ, tol > 0 → G.Uniform k a b h ζ L fun S u v =>
    Reduction.Valid g (G.A S.ξ) (G.R S.ξ) (gradeOrder k) u v S.e ∧
    Evolves (G.A S.ξ S.e) S.e u v ∧ G.Lines S.ξ u v ∧ G.test S.ξ u v (G.Tstar S.ξ u v) = 1 ∧
    (OnPairs u v fun s t => ‖G.Vplus k R₀ C₀ S t s‖ ≤ C * S.e^(-M)) ∧
    ↑(-tol : ℝ) ≤ loss S.η (G.tested k R₀ C₀ S u v)
/-- Relative error plus a separate arbitrary exponential residual. The last estimate is (6.17). -/
def Accuracy (k : ℕ) (R₀ C₀ K R CK M C : ℝ) (S : Scale q) (u v : ℝ) :=
  let B := G.B k S u v R
  let Z := G.central k R₀ C₀ R CK S
  let T := G.tested k R₀ C₀ S u v
  S.t G.c u < -R ∧ R < S.t G.c v ∧ Comparable C |B| 1 ∧ |Z| ≤ C * S.e^(-M) ∧
  ‖G.Vplus k R₀ C₀ S v u - G.approx k R₀ C₀ R CK S u v‖ ≤
    C * S.α^(k-1) * (|B*Z| * S.η + Real.exp (-K/S.η)) ∧
  |clipped S.η T K - clipped S.η Z K| ≤ C*S.η
/-- The fixed choices for the requested depth K. -/
def Precision (k : ℕ) (a b h ζ L R₀ C₀ K R CK : ℝ) :=
  R₀ < R ∧ 0 < CK ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ C > 0,
    G.Uniform k a b h ζ L (G.Accuracy k R₀ C₀ K R CK M C)
end Graded

/-- Lemma 6.3, Theorem 6.5 and Corollary 6.6 through (6.17). -/
def GradedSpec : Prop :=
  ∀ n g q k : ℕ, 3 ≤ k → ∀ G : Graded n g q, ∀ a b, G.Short k a b →
  ∀ h > 0, ∀ ζ L, ScaleRange k ζ L →
    ∀ᶠ R₀ in atTop, 0 < R₀ ∧ G.ActionLaw k a b h ζ L R₀ ∧
      ∀ᶠ C₀ in atTop, 0 < C₀ ∧ G.Bounded k a b h ζ L R₀ C₀ ∧
        ∀ K > 0, ∃ R CK, G.Precision k a b h ζ L R₀ C₀ K R CK

/-! The following are the only intentional holes in this module. -/

/-- Reduction (3.5)–(3.6) for Definition 6.1. Unproved statement for review. -/
theorem localReduction : LocalSpec := by sorry

/-- Lemma 6.3, Theorem 6.5 and Corollary 6.6 through (6.17). Unproved statement for review. -/
theorem gradedTransfer : GradedSpec := by sorry

end ReturnLaws
end
