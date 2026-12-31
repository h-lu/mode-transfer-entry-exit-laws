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
/-- Linearization at the indicated displaced slow coordinate. -/
def lin (x : ℝ) (w : Vec d) (e : ℝ) := fderiv ℝ (fun y => P.F x w y e) 0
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

/-! ## The two nonlinear end layers, Construction 2.2 -/

/-- Entrance path on the whole forward half-line. -/
abbrev EntryPath (n d : ℕ) := (ℝ → Vec d) × (ℝ → Vec n)
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The continuation from the prescribed incident vector, including e = 0. -/
def EntryIVP (X : ℝ → ℝ) (δ e : ℝ) (Y : EntryPath n d) :=
  Y.1 0 = P.w₀ ∧ Y.2 0 = δ • P.θ ∧ ∀ s ≥ 0, let x := P.a + X (e*s)
    HasDerivAt Y.1 (e • P.G x (Y.1 s) (Y.2 s) e) s ∧ HasDerivAt Y.2 (P.F x (Y.1 s) (Y.2 s) e) s
/-- Selected continued trajectory, checked in EntryData. -/
def layer (X : ℝ → ℝ) (δ e : ℝ) := Classical.epsilon (P.EntryIVP X δ e)
/-- The true displacement after exhaustion of the entry transient. -/
def star (X : ℝ → ℝ) (δ e : ℝ) := limUnder atTop (P.layer X δ e).1
/-- Full displaced linearization (2.7). -/
def A (X : ℝ → ℝ) (δ e x : ℝ) := P.lin x (P.star X δ e) e
end Passage

/-! ## Coefficients of actual smooth functions -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Right Taylor coefficient in ε, with the factorial included. -/
def coeff (i : ℕ) (f : ℝ → E) := (i.factorial : ℝ)⁻¹ • iteratedDerivWithin i f (Ici 0) 0
/-- Finite evaluation through degree j inclusive. -/
def trunc (j : ℕ) (f : ℕ → E) (e : ℝ) := ∑ i ∈ Finset.range (j+1), e^i • f i
end

/-! ## Weak incidence, Construction 3.3 -/

/-- Coefficients of the adjoint row and its scalar rate. -/
structure DualSeries (n : ℕ) where
  row : ℕ → ℝ → Row n
  α : ℕ → ℝ → ℝ
deriving Inhabited

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The gauge and the formal row equation at every order on the stopped interval. -/
def Dual (X : ℝ → ℝ) (δ : ℝ) (R : DualSeries n) :=
  ∃ r > 0, MapsTo X (Ici 0) (Icc 0 r) ∧ Icc P.a (P.a+r) ⊆ P.regularSet ∧
  ∀ j, SmoothNear (R.row j) (Icc P.a (P.a+r)) ∧ SmoothNear (R.α j) (Icc P.a (P.a+r)) ∧
    ∀ x ∈ Icc P.a (P.a+r),
      R.row 0 x = P.l x ∧ R.α 0 x = P.lam x ∧ (j > 0 → R.row j x (P.r x) = 0) ∧
      let L := fun z e => trunc j (fun i => R.row i z) e
      let B := trunc j (fun i => R.α i x)
      coeff j (fun e => e • deriv (fun z => L z e) x + (L x e).comp (P.A X δ e x)
        - B e • L x e) = 0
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
/-- Diagonal correction for the transfer coefficient. -/
def H (x : ℝ) := D.b 1 0 x * exp (∫ t in (0 : ℝ)..x, D.b 0 0 t - D.b 1 1 t)
/-- Gaussian moment integrand for a real crossing variable. -/
def momentFn (ξ : ℝ) (j : ℕ) (t : ℝ) :=
  (t : ℂ)^j * exp (I * ξ * t - deriv D.g 0 * (t : ℂ)^2 / 2)
/-- Exact integral over the line. -/
def moment (ξ : ℝ) (j : ℕ) := ∫ t, D.momentFn ξ j t
/-- The two retained terms of (5.1) per unit complex input. -/
def nearValue (h ξ : ℝ) :=
  h * (D.H 0 * D.moment ξ 0 + h *
    (deriv D.H 0 * D.moment ξ 1 - D.H 0 * iteratedDeriv 2 D.g 0 / 6 * D.moment ξ 3))
end Oscillation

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
end Oscillator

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
/-- Scaled polynomial retaining every term, e' = 0 or e' = ε at fixed α and ξ. -/
def F (J : ℕ) (S : Scale q) (e' t : ℝ) :=
  let D := G.weights S.α
  (1/S.α) • (D.inverse * (G.star J S.ξ e' (S.x G.c t) - G.lc • 1) * D)
/-- Unaugmented rate, used in §7. -/
def rate (J : ℕ) (S : Scale q) (x : ℝ) := absc (G.star J S.ξ S.e x)
/-- The normalized full propagator for a supplied actual rate. -/
def V (S : Scale q) (rate : ℝ → ℝ) := normEvol (G.A S.ξ S.e) rate S.e
end Graded

/-- The two integrated estimates from (6.10). -/
def Growth (rate old : ℝ → ℝ) (u v α shift C tol : ℝ) :=
  IntervalIntegrable rate volume u v ∧
  |(∫ x in u..v, rate x - old x) - α^2*shift| ≤ tol*α^2 ∧
  (∫ x in u..v, |rate x - old x|) ≤ C*α^2

/-! ## Two simple turns and the scalar phase -/

/-- Two and only two simple turns in the interior, with the specified signs. -/
def Turns (Q : ℝ → ℝ) (a l r b : ℝ) :=
  a < l ∧ l < r ∧ r < b ∧ Q l = 0 ∧ Q r = 0 ∧ deriv Q l ≠ 0 ∧ deriv Q r ≠ 0 ∧
  (∀ t ∈ Ioo l r, Q t < 0) ∧ (∀ t ∈ Ico a l ∪ Ioc r b, 0 < Q t)
/-- Phase integral including both current turns. -/
def theta (Q : ℝ → ℝ) (a b : ℝ) :=
  ∫ t in a..b, Real.sqrt (max (-Q t) 0)
/-- Positive growth for the scalar second-order equation. -/
def positiveRoot (Q : ℝ → ℝ) (t : ℝ) := Real.sqrt (max (Q t) 0)

namespace Airy
/-- Compact family in the C⁶ topology on [a,b], by the sequential criterion. -/
def Compact (a b : ℝ) (K : Set (ℝ → ℝ)) :=
  (∀ Q ∈ K, ContDiffOn ℝ 6 Q (Icc a b) ∧ ∃ l r, Turns Q a l r b) ∧
  ∀ f : ℕ → ℝ → ℝ, (∀ i, f i ∈ K) → ∃ Q ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ j ≤ 6, ∀ tol > 0, ∀ᶠ i in atTop, ∀ x ∈ Icc a b,
      |iteratedDerivWithin j (f (φ i)) (Icc a b) x - iteratedDerivWithin j Q (Icc a b) x| < tol
/-- First-order system for the state (w,ηw′). -/
def A (Q : ℝ → ℝ) (t : ℝ) : Op 2 :=
  outer (axis 0) (coordinate 1) + Q t • outer (axis 1) (coordinate 0)
/-- Scalar weight for each endpoint of a subinterval. -/
def weight (Q : ℝ → ℝ) (η t : ℝ) := (|Q t| + η^(2/3 : ℝ)) ^ (-1/4 : ℝ)
/-- Rank-one Airy approximation with the factor of two. -/
def bridge (Q : ℝ → ℝ) (a b η : ℝ) : Op 2 :=
  let l := Real.sqrt (Q a)
  let r := Real.sqrt (Q b)
  (2 * Real.sqrt (l/r) * Real.cos (theta Q a b/η)) •
    outer (axis 0 + r • axis 1) ((1/2 : ℝ) • (coordinate 0 + l⁻¹ • coordinate 1))
/-- Lemma G.1 with the actual normalized evolution and weights on every subinterval. -/
def Spec : Prop :=
  ∀ a b : ℝ, a < b → ∀ K, Compact a b K → ∃ C > 0, Small fun η => ∀ Q ∈ K,
    let W := normEvol (A Q) (positiveRoot Q) η
    Evolves (A Q) η a b ∧ (OnPairs a b fun s t => ‖W t s‖ ≤ C * weight Q η t * weight Q η s) ∧
      ‖W b a - bridge Q a b η‖ ≤ C*η
end Airy

/-! ## Isolated leading pairs, with the real row allowed to move -/

/-- Order-zero spectral split of a two-dimensional leading space. -/
def SplitPair {g : ℕ} (A T : Op g) :=
  let H := T.inverse * A * T
  2 ≤ g ∧ InversePair T T.inverse ∧ blockPart 2 H = H ∧ Separated 2 H
/-- Projection along the separated complement. The spectral split need not be orthogonal. -/
def pairProj {g : ℕ} (A : Op g) :=
  let T := Classical.epsilon (SplitPair A)
  T * headProj g 2 * T.inverse
/-- Assemble a two-by-two matrix from two real rows. -/
def rows (p q : Row 2) := outer (axis 0) p + outer (axis 1) q

/-- A closed interval of pair leadership and its disjointly extended cuts a,b. -/
structure PairCuts (g : ℕ) where
  a : ℝ
  l : ℝ
  r : ℝ
  b : ℝ
  p : ℝ → Row g

/-- A fixed smooth limiting frame for the interval, constructed from the spectral hypotheses. -/
structure Window (g : ℕ) extends PairCuts g where
  T : ℝ → Op g

namespace Window
variable {g : ℕ} (W : Window g)
/-- Discriminant of the restricted two-by-two matrix in the limiting frame. -/
def disc (F : ℝ → Op g) (t : ℝ) :=
  let M := mat (groupBlock 2 ((W.T t).inverse * F t * W.T t))
  M.trace^2 - 4*M.det
/-- The two cyclic tests restricted to the first two columns. -/
def cyclic (A T : Op g) (t : ℝ) :=
  let Y := T.comp (insertAt g 2 0)
  rows ((W.p t).comp Y) (((W.p t).comp A).comp Y)
/-- Hypotheses on one extended interval for the limiting matrix. -/
def Hyp (F : ℝ → Op g) :=
  Turns (W.disc F) W.a W.l W.r W.b ∧ SmoothNear W.p (Icc W.a W.b) ∧
  SmoothNear W.T (Icc W.a W.b) ∧ ∀ t ∈ Icc W.a W.b,
    SplitPair (F t) (W.T t) ∧
    InversePair (W.cyclic (F t) (W.T t) t) (W.cyclic (F t) (W.T t) t).inverse
/-- Project both parts of the limiting basis onto the current separated groups. -/
def projected (F : ℝ → Op g) (t : ℝ) :=
  let P := pairProj (F t)
  let E := headProj g 2
  P * W.T t * E + (1-P) * W.T t * (1-E)
/-- Normalize the first two columns by (p,pF). Hence p restricts to (1,0). -/
def basis (F : ℝ → Op g) (t : ℝ) :=
  let T := W.projected F t
  let U := W.cyclic (F t) T t
  T * (((insertAt g 2 0).comp U.inverse).comp (extractAt 2 g 0) + (1-headProj g 2))
end Window

namespace Window
variable {g : ℕ} (W : Window g)
/-- Pair polynomial through η³ with F held fixed as the order-zero matrix.
The derivative of the normalized frame includes that of the moving row. -/
def M (F : ℝ → Op g) (η : ℝ) :=
  Reduction.polynomial 2 (fun _ => F) (W.basis F) 3 η
/-- Map from reduced coordinates to (u₁, ηu₁′). -/
def chart (F : ℝ → Op g) (η t : ℝ) :=
  rows (coordinate 0) ((coordinate 0).comp (W.M F η t))
/-- Row (b₀,a) in the scalar second-order equation. -/
def scalar (F : ℝ → Op g) (η t : ℝ) :=
  let R := W.M F η
  let p := coordinate (0 : Fin 2)
  (p.comp (R t * R t + η • deriv R t)).comp (W.chart F η t).inverse
/-- First-derivative coefficient a. -/
def traceCoeff (F : ℝ → Op g) (η t : ℝ) := W.scalar F η t (axis 1)
/-- Current potential after removal of the first derivative. -/
def Q (F : ℝ → Op g) (η t : ℝ) :=
  let a := W.traceCoeff F η
  W.scalar F η t (axis 0) + a t ^ 2/4 - η * deriv a t / 2
/-- Use the current potential also for the phase. -/
def phase (F : ℝ → Op g) (η : ℝ) := theta (W.Q F η) W.a W.b
/-- The residual amplitude integral in (7.7). -/
def H (F : ℝ → Op g) (η : ℝ) :=
  (∫ t in W.a..W.b, W.traceCoeff F η t/2 + positiveRoot (W.Q F η) t - absc (F t))/η
/-- The multiplier for this extended interval. -/
def cosine (F : ℝ → Op g) (η : ℝ) := 2*Real.cos (W.phase F η/η)
/-- Actual validity of all projections, changes of coordinates and current turns. -/
def Valid (F : ℝ → Op g) (η : ℝ) :=
  Reduction.Valid 2 (fun _ => F) (W.basis F) 3 W.a W.b η ∧
  (∀ t ∈ Icc W.a W.b,
    SplitPair (F t) (Classical.epsilon (SplitPair (F t))) ∧
    SplitPair (F t) (W.basis F t) ∧ W.cyclic (F t) (W.basis F t) t = 1 ∧
    InversePair (W.chart F η t) (W.chart F η t).inverse) ∧
  ∃ l r, Turns (W.Q F η) W.a l r W.b
end Window

/-! ## Exterior line transport and ordered conversion at the windows -/
namespace Window
variable {g : ℕ}
/-- All pair intervals and no other loss of an isolated leading real line. -/
def Arrangement (F : ℝ → Op g) (ws : List (Window g)) :=
  ws.Pairwise (fun W Z => W.b < Z.a) ∧ (∀ W ∈ ws, W.Hyp F) ∧
    ∀ t, (∀ W ∈ ws, t ∉ Icc W.l W.r) → Leader (F t) (absc (F t)) 0
/-- Smooth unit leading vectors on the regular pieces, including all extended cuts. -/
def Exterior (F : ℝ → Op g) (s t : ℝ) (ws : List (Window g)) (p : ℝ → Line g) :=
  let E := {x ∈ Icc s t | ∀ W ∈ ws, x ∉ Ioo W.a W.b}
  SmoothNear (fun x => ((p x).r,(p x).l)) E ∧
  ∀ x ∈ E, Leader (F x) (absc (F x)) 0 ∧ UnitLine (F x) (absc (F x)) (p x).r (p x).l
/-- Transport P(y,x) from (7.8). -/
def transport (p : ℝ → Line g) (y x : ℝ) :=
  Real.exp (-(∫ t in x..y, (p t).l (deriv (fun z => (p z).r) t))) • outer (p y).r (p x).l
/-- Window map without the cosine, acting on the incident leading line. -/
def convert (W : Window g) (F : ℝ → Op g) (η : ℝ) (p : ℝ → Line g) :=
  let Q := W.Q F η
  let d := Real.exp (W.H F η) * (Q W.a / Q W.b)^(1/4 : ℝ) *
    W.p W.a (p W.a).r / W.p W.b (p W.b).r
  d • outer (p W.b).r (p W.a).l
/-- Compose all pieces chronologically, including the terminal regular piece. -/
def compose (F : ℝ → Op g) (η : ℝ) (p : ℝ → Line g) (t : ℝ) :
    List (Window g) → ℝ → Op g
  | [], s => transport p t s
  | W :: ws, s => compose F η p t ws W.b * W.convert F η p * transport p W.a s
/-- Product of the signed oscillating factors. The empty product is one. -/
def oscillation (F : ℝ → Op g) (η : ℝ) (ws : List (Window g)) :=
  (ws.map (fun W => W.cosine F η)).prod
/-- Every conversion is defined for the current matrix and chosen cuts. -/
def Ready (F : ℝ → Op g) (η s t : ℝ) (ws : List (Window g)) (p : ℝ → Line g) :=
  Exterior F s t ws p ∧ ∀ W ∈ ws, s < W.a ∧ W.b < t ∧ W.Valid F η ∧
    W.p W.a (p W.a).r ≠ 0 ∧ W.p W.b (p W.b).r ≠ 0
end Window

/-! ## Fixed leading chains, (7.1)–(7.4) -/

/-- Reduction degree of the signed single-chain problem. -/
def chainOrder (k m : ℕ) := 6*(k+m+1)
/-- Spatial exponent for the closing term. -/
def exponent (k m : ℕ) : ℝ := (m : ℝ)/k
/-- Signed-chain scale, with no varying unfolding parameter. -/
def chainScale (k m : ℕ) (e : ℝ) : Scale 0 := ⟨e, e ^ exponent k m, 0⟩
/-- Polynomial exponent allowing singular weights at the ends of a subinterval. -/
def pairBound (k : ℕ) (ρ : ℝ) := ρ * ((k:ℝ)-1) + (1-2*ρ)/3

namespace Graded
variable {n k : ℕ} (G : Graded n k 0)
/-- Unit superdiagonal. -/
def shiftMatrix (k : ℕ) : Op k := op fun i j => if i.val+1 = j.val then 1 else 0
/-- Current Taylor coefficient of the reduced polynomial in chain coordinates. -/
def entry (m j : ℕ) (x : ℝ) :=
  mat (Reduction.term k (G.A 0) (G.R 0) (chainOrder k m) j x)
/-- The actual bottom-left coefficient at c. -/
def corner (m : ℕ) := G.entry m m G.c G.hi G.lo
/-- Conditions (7.2). Since E is a polynomial, the strict power conditions are exactly
vanishing of all positive coefficients with order j satisfying jk ≤ m(i−l+1). -/
def Chain (m : ℕ) (u v : ℝ) :=
  3 ≤ k ∧ 1 ≤ m ∧ 2*m < k ∧ G.Short k u v ∧ G.corner m ≠ 0 ∧
  (∀ i, G.level i = i.val) ∧ StrictMono (fun i => G.slope i G.c) ∧
  ∀ x ∈ Icc u v, G.U x = shiftMatrix k ∧ (∀ i l, i ≠ l → mat (G.D₀ x) i l = 0) ∧
    (∀ j ∈ Ioo 0 m, G.entry m j x G.hi G.lo = 0) ∧
    ∀ i l : Fin k, l < i → (i,l) ≠ (G.hi,G.lo) →
      ∀ j ∈ Ioc 0 (chainOrder k m), j*k ≤ m*(i.val-l.val+1) → G.entry m j x i l = 0
/-- Current F_ε, as distinct from the limiting companion matrix. -/
def signedF (m : ℕ) (e : ℝ) := G.F (chainOrder k m) (chainScale k m e) e
/-- Limiting matrix of (7.3), with signed corner. -/
def circle (m : ℕ) (t : ℝ) :=
  t • G.D₀ G.c + shiftMatrix k + G.corner m • outer (axis G.hi) (coordinate G.lo)
/-- Homogeneous condition for (7.12). -/
def Homogeneous (m : ℕ) (u v : ℝ) :=
  Small fun e => let S := chainScale k m e
    EqOn (G.signedF m e) (G.circle m) (Icc (S.t G.c u) (S.t G.c v))
/-- A single negative-corner window with first-coordinate restriction. -/
def OnePair (m : ℕ) (W : Window k) :=
  Window.Arrangement (G.circle m) [W] ∧ W.l < 0 ∧ 0 < W.r ∧
    EqOn W.p (fun _ => coordinate G.lo) (Icc W.a W.b)
/-- The actual phase for this choice of pair cuts. -/
def angle (m : ℕ) (W : Window k) (e : ℝ) :=
  W.phase (G.signedF m e) (chainScale k m e).η
end Graded

/-- Largest extreme unperturbed slope contribution. -/
def Graded.envelope {n g : ℕ} (G : Graded n g 0) (t : ℝ) :=
  max (t * G.slope G.lo G.c) (t * G.slope G.hi G.c)

namespace Graded
variable {n k : ℕ} (G : Graded n k 0)
/-- Polynomial p_t in (7.4), evaluated at z. -/
def characteristic (t : ℝ) (z : ℂ) := ∏ i, (z - ↑(t * G.slope i G.c))
/-- Positive-corner real root, for either sign of the physical corner. -/
def Above (m : ℕ) (t l : ℝ) :=
  G.envelope t < l ∧ G.characteristic t l = ↑|G.corner m|
/-- The selected l₊. -/
def positive (m : ℕ) (t : ℝ) : ℝ := Classical.epsilon (G.Above m t)
/-- Signed leading root with nonnegative imaginary part. -/
def Rightmost (m : ℕ) (t : ℝ) (z : ℂ) :=
  0 ≤ z.im ∧ G.characteristic t z = ↑(G.corner m) ∧
    ∀ w, G.characteristic t w = ↑(G.corner m) → w.re ≤ z.re
/-- The selected l, using the upper boundary value. -/
def leading (m : ℕ) (t : ℝ) : ℂ := Classical.epsilon (G.Rightmost m t)
/-- Real action. -/
def Jplus (m : ℕ) := ∫ t, G.positive m t - G.envelope t
/-- Rotation angle for the complex action. -/
def rotation (m : ℕ) : ℝ := if G.corner m < 0 then 2*Real.pi/k else 0
/-- Integrand of one of the two half-line quadratures in (F.1). -/
def quad (i : Fin k) (σ y : ℝ) :=
  (∏ j, (y + σ*(G.slope i G.c - G.slope j G.c))) ^ (-2/(k : ℝ))
/-- Signed roots, including the two simple turns and their multiplicities. -/
def Roots (m : ℕ) :=
  (∀ t,
    (G.Above m t (G.positive m t) ∧ ∀ w, G.Above m t w → w = G.positive m t) ∧
    (G.Rightmost m t (G.leading m t) ∧ ∀ w, G.Rightmost m t w → w = G.leading m t) ∧
    (∀ z, (cp (G.circle m t)).eval z = G.characteristic t z - ↑(G.corner m))) ∧
  (0 < G.corner m → ∀ t, G.leading m t = ↑(G.positive m t) ∧ Leader (G.circle m t) (G.positive m t) 0) ∧
  (G.corner m < 0 → ∃ W, G.OnePair m W ∧
    ∀ t, let z := G.leading m t
      let A := G.circle m t
      (t ∈ Ioo W.l W.r → 0 < z.im ∧ (cp A).rootMultiplicity z = 1 ∧
        (cp A).rootMultiplicity (conj z) = 1 ∧
        ∀ w : ℂ, (cp A).eval w = 0 → w ≠ z → w ≠ conj z → w.re < z.re) ∧
      (t = W.l ∨ t = W.r → z.im = 0 ∧ (cp A).rootMultiplicity z = 2 ∧
        ∀ w : ℂ, (cp A).eval w = 0 → w ≠ z → w.re < z.re) ∧
      (t ∉ Icc W.l W.r → z.im = 0 ∧ Leader A z.re 0))
/-- Integrability, real quadrature, and the complex identity (7.5). -/
def Actions (m : ℕ) :=
  Integrable (fun t => G.positive m t - G.envelope t) ∧ 0 < G.Jplus m ∧
  IntegrableOn (G.quad G.lo (-1)) (Ioi 0) ∧ IntegrableOn (G.quad G.hi 1) (Ioi 0) ∧
  G.Jplus m = |G.corner m| ^ (2/(k : ℝ)) / 2 *
    ((∫ y in Ioi 0, G.quad G.lo (-1) y) + ∫ y in Ioi 0, G.quad G.hi 1 y) ∧
  Integrable (fun t => G.leading m t - ↑(G.envelope t)) ∧
  (∫ t, G.leading m t - ↑(G.envelope t)) = Complex.exp (Complex.I * G.rotation m) * G.Jplus m
end Graded

/-- Lemma 7.1 including the physical growth and its L¹ estimate. -/
def SignedActionSpec : Prop :=
  ∀ n k m : ℕ, ∀ G : Graded n k 0, ∀ a b, G.Chain m a b →
    G.Roots m ∧ G.Actions m ∧ ∀ h > 0, ∃ C > 0, ∀ tol > 0, Small fun e =>
      ∀ u v, G.Ends a b h u v → let S := chainScale k m e
        Growth (G.rate (chainOrder k m) S) (G.lam 0) u v S.α
          (G.Jplus m * Real.cos (G.rotation m)) C tol

/-! ## The normalized map across one chain or several pairs -/
namespace Graded
variable {n g : ℕ} (G : Graded n g 0)
/-- The (last,first) entry after all regular transports and conversion maps.
For one window with row e₁ᵀ this is (7.9), since (Q_l/Q_r)^(1/4) = √(q_l/q_r). -/
def multiplier (J : ℕ) (S : Scale 0) (ws : List (Window g)) (u v : ℝ) (p : ℝ → Line g) :=
  let T := Window.compose (G.F J S S.e) S.η p (S.t G.c v) ws (S.t G.c u)
  (T (axis G.lo)) G.hi
/-- Current regular pieces and valid pair changes for these endpoints. -/
def Pieces (J : ℕ) (S : Scale 0) (ws : List (Window g)) (u v : ℝ) (p : ℝ → Line g) :=
  Window.Ready (G.F J S S.e) S.η (S.t G.c u) (S.t G.c v) ws p
/-- Only the homogeneous corner uses an explicit limiting phase in this estimate. -/
def Absolute (k J : ℕ) (S : Scale 0) (u v z C : ℝ) :=
  let V := G.V S (G.rate J S)
  ‖V v u - (S.α^(k-1) * z) • G.Tstar 0 u v‖ ≤ C * S.α^(k-1) * S.η
/-- Fixed exponent on every subinterval, current pair computation and absolute map error.
The positivity switch distinguishes the chain from the general window product. -/
def WindowMap (k J : ℕ) (S : Scale 0) (ws : List (Window g)) (positiveB : Prop)
    (u v M b₁ b₂ C : ℝ) :=
  let V := G.V S (G.rate J S)
  let D := Window.oscillation (G.F J S S.e) S.η ws
  Reduction.Valid g (G.A 0) (G.R 0) J u v S.e ∧ Evolves (G.A 0 S.e) S.e u v ∧ G.Lines 0 u v ∧
  (OnPairs u v fun s t => ‖V t s‖ ≤ C * S.e^(-M)) ∧
  (∃ p, G.Pieces J S ws u v p) ∧ ∀ p, G.Pieces J S ws u v p →
    let B := G.multiplier J S ws u v p
    b₁ ≤ |B| ∧ |B| ≤ b₂ ∧ (positiveB → 0 < B) ∧ G.Absolute k J S u v (B*D) C
end Graded

namespace Graded
variable {n k : ℕ} (G : Graded n k 0)
/-- D of (7.10), including D = 1 with no turn. -/
def oscillation (m : ℕ) (ws : List (Window k)) (e : ℝ) :=
  Window.oscillation (G.signedF m e) (chainScale k m e).η ws
/-- Admissible positive- or negative-corner choice of windows. -/
def Choice (m : ℕ) (ws : List (Window k)) :=
  (0 < G.corner m ∧ ws = []) ∨ (G.corner m < 0 ∧ ∃ W, ws = [W] ∧ G.OnePair m W)
/-- On this possibly sparse set of ε, η/|D| tends to zero. -/
def Away (m : ℕ) (ws : List (Window k)) (E : Set ℝ) :=
  ∀ tol > 0, Small fun e => e ∈ E → let D := G.oscillation m ws e
    D ≠ 0 ∧ (chainScale k m e).η / |D| < tol
/-- Relative error for incident unit vectors with uniformly nonzero leading component. -/
def Relative (m : ℕ) (ws : List (Window k)) (e u v β C : ℝ) :=
  let S := chainScale k m e
  let J := chainOrder k m
  let D := G.oscillation m ws e
  let V := G.V S (G.rate J S)
  ∀ p, G.Pieces J S ws u v p → ∀ z : Vec n, ‖z‖ = 1 → β ≤ |G.row 0 u z| →
    let B := G.multiplier J S ws u v p
    let value := ‖(S.α^(k-1)*B*D) • G.Tstar 0 u v z‖
    0 < value ∧ |‖V v u z‖ / value - 1| ≤ C*S.η/|D|
/-- Phase limit and continuity for the negative corner. -/
def PhaseLaw (m : ℕ) (W : Window k) :=
  let θ₀ := G.Jplus m * Real.sin (2*Real.pi/k)
  0 < θ₀ ∧ Tendsto (G.angle m W) (𝓝[>] 0) (𝓝 θ₀) ∧
    ∃ r > 0, ContinuousOn (G.angle m W) (Ioo 0 r)
end Graded

/-- Theorem 7.3 with the absolute oscillating bracket and the restricted relative estimate. -/
def SignedSpec : Prop :=
  ∀ n k m : ℕ, ∀ G : Graded n k 0, ∀ a b, G.Chain m a b →
    (∃ ws, G.Choice m ws) ∧ (∀ W, G.corner m < 0 → G.OnePair m W → G.PhaseLaw m W) ∧
    ∀ ws, G.Choice m ws → ∀ h > 0,
      (∃ b₁ > 0, ∃ b₂ > b₁, ∃ C > 0, Small fun e => ∀ u v, G.Ends a b h u v →
        G.WindowMap k (chainOrder k m) (chainScale k m e) ws True u v
          (pairBound k (exponent k m)) b₁ b₂ C) ∧
      ∀ β > 0, ∃ C > 0, ∀ E, G.Away m ws E → Small fun e => e ∈ E →
        ∀ u v, G.Ends a b h u v → G.Relative m ws e u v β C

namespace Graded
variable {n k : ℕ} (G : Graded n k 0)
/-- Transport C₊ in (7.11). The adjacent indices i,j stand for j−1,j in zero-based numbering. -/
def Cplus (m : ℕ) :=
  let d := fun i => G.slope i G.c
  |G.corner m| ^ (1 - 1/(k : ℝ)) *
    ∏ i : Fin k, ∏ j : Fin k, if i.val + 1 = j.val then
      ((d G.hi - d i)/(d j - d G.lo)) ^ ((j.val : ℝ)/k - 1/2) else 1
/-- With a negative corner the order-one phase shift is π(1−1/k). -/
def homogeneousValue (m : ℕ) (e : ℝ) :=
  let θ₀ := G.Jplus m * Real.sin (2*Real.pi/k)
  let ψ := Real.pi * (1 - 1/(k:ℝ))
  if G.corner m < 0 then 2 * G.Cplus m * Real.cos (θ₀/(chainScale k m e).η + ψ)
  else G.Cplus m
end Graded

/-- Corollary 7.4. This replacement is restricted to the exactly homogeneous scaled equation. -/
def ConstantPhaseSpec : Prop :=
  ∀ n k m : ℕ, ∀ G : Graded n k 0, ∀ a b, G.Chain m a b → G.Homogeneous m a b →
    0 < G.Cplus m ∧ ∀ h > 0, ∃ C > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      G.Absolute k (chainOrder k m) (chainScale k m e) u v (G.homogeneousValue m e) C

/-! The following are the only intentional holes in this module. -/

/-- Lemma 7.1 with the real quadrature (F.1). Unproved statement for review. -/
theorem signedAction : SignedActionSpec := by sorry

/-- Theorem 7.3 and Construction 7.2. Unproved statement for review. -/
theorem signedMap : SignedSpec := by sorry

/-- Corollary 7.4. Unproved statement for review. -/
theorem constantPhase : ConstantPhaseSpec := by sorry

end ReturnLaws
end
