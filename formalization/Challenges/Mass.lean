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
/-- A positive null sequence. No monotonicity is needed for estimates. -/
def NullSeq (e : ℕ → ℝ) : Prop := Tendsto e atTop (𝓝[>] (0 : ℝ))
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

/-! ## The three coupled modes, §4.4 -/
namespace Triple
/-- The zero after initial contraction. -/
def b (d : ℝ) := (Real.sqrt (5-4*(max d 0)^2)-1)/2
end Triple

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
/-- Current linear rate εM′/M. -/
def linearRate (e x : ℝ) := e * deriv (fun t => ‖P.Y e t‖) x / ‖P.Y e x‖
/-- Actual homogeneous evolution and its initial data. -/
def Linear (e : ℝ) :=
  Evolves (P.A e) e P.u P.v ∧ P.Y e P.u = P.input e ∧
    ∀ x ∈ Icc P.u P.v, HasDerivAt (P.Y e) ((1/e) • P.A e x (P.Y e x)) x
end Contact

/-! ## Nonlinear terminal experiment without additional evolving slow coordinates -/

/-- The sign is fixed along the input family. The two integer orders are independent of s. -/
structure Feedback (s : ℕ) where
  P : Contact s
  n : ℕ
  p : ℕ
  σ : ℝ
  N : ℝ → Vec s → ℝ → Vec s

namespace Feedback
variable {s : ℕ} (D : Feedback s)
/-- Unscaled physical section X(t). -/
def X := D.P.X D.n
/-- Leading contact coefficient. -/
def α := D.P.α D.n
/-- Signed order-zero right column. -/
def r₀ (x : ℝ) := D.σ • D.P.r x
/-- Signed order-zero left test. -/
def l₀ (x : ℝ) := D.σ • D.P.l x
/-- Full vector field per unit fast time with x as slow coordinate. -/
def field (x : ℝ) (y : Vec s) (e : ℝ) := D.P.A e x y + D.N x y e
/-- Homogeneous polynomial term using the symmetric multilinear derivative with factorial. -/
def homogeneous (x : ℝ) (y : Vec s) (e : ℝ) :=
  ((D.p+1).factorial : ℝ)⁻¹ •
    iteratedFDeriv ℝ (D.p+1) (fun v => D.N x v e) 0 (fun _ => y)
/-- The oriented nonlinearity, (9.2). -/
def c := D.l₀ D.P.b (D.homogeneous D.P.b (D.r₀ D.P.b) 0)
/-- Current projection of the leading nonlinear term. -/
def projected (e x : ℝ) := D.P.dual e x (D.homogeneous x (D.P.unit e x) e)
/-- Vanishing including degrees zero and one on the indicated whole interval. -/
def Vanishes (j : ℕ) (a b : ℝ) :=
  SmoothNear (fun z : ℝ × Vec s × ℝ => D.N z.1 z.2.1 z.2.2) (Icc a b ×ˢ {0} ×ˢ {0}) ∧
  ∃ r > 0, ∀ x ∈ Icc a b, ∀ e ∈ Icc 0 r, ∀ i ≤ j,
    iteratedFDeriv ℝ i (fun y => D.N x y e) 0 = 0
/-- The smooth local hypotheses with fixed sign, and the additional condition for a shot from u. -/
def Admissible (fromU : Bool) :=
  D.P.Regular D.n ∧ D.P.Controlled ∧ |D.σ| = 1 ∧
  (Small fun e => sgn (D.P.D e) = D.σ) ∧ 1 ≤ D.p ∧ D.c ≠ 0 ∧
  (∃ r > 0, D.Vanishes D.p (D.P.b-r) (D.P.b+r)) ∧
  (fromU = true → D.Vanishes 1 D.P.u D.P.v)
end Feedback

/-- T₁ and the radius are fixed for a whole ray. fromU distinguishes the two experiments. -/
structure Shot (s : ℕ) where
  D : Feedback s
  fromU : Bool
  T₁ : ℝ
  δ : ℝ

/-- Any nonnegative allowance tending to zero. -/
def Allowance (ω₀ : ℝ → ℝ) :=
  (Small fun e => 0 ≤ ω₀ e) ∧ Tendsto ω₀ (𝓝[>] 0) (𝓝 0)
/-- The height range (9.4). -/
def RangeD (ω₀ : ℝ → ℝ) (e d : ℝ) :=
  0 < d ∧ |e * Real.log d| ≤ ω₀ e
/-- The enlarged range for the exact comparisons. -/
def Wide (ω₀ : ℝ → ℝ) := RangeD (fun e => ω₀ e + 2*e*logScale e)

namespace Shot
variable {s : ℕ} (S : Shot s)
/-- Fix T₁ first, then the small positive radius. -/
def Outer (D : Feedback s) (fromU : Bool) (law : Shot s → Prop) :=
  Small fun T₁ => D.P.Coordinate D.n T₁ D.X ∧ D.Vanishes D.p (D.X (-T₁)) (D.X T₁) ∧
    Small fun δ => law ⟨D,fromU,T₁,δ⟩
/-- Fix a sufficiently small observation parameter after the radius. -/
def Inner (law : ℝ → Prop) := Small fun T₀ => T₀ < S.T₁/2 ∧ law T₀
/-- Entrance to the local contact region. -/
def left := S.D.X (-S.T₁)
/-- Actual shooting section. -/
def start := if S.fromU then S.D.P.u else S.left
/-- Reference height d_ε from the actual linear continuation. -/
def dLin (e : ℝ) := S.D.P.height S.δ e
/-- Linear size on the ray, with the same normalized direction for every d. -/
def M (e d x : ℝ) := (d / S.dLin e) * ‖S.D.P.Y e x‖
/-- Data for the shot from x₋ or the rescaled upstream input of Corollary 9.6. -/
def data (e d : ℝ) :=
  if S.fromU then (d / S.dLin e) • S.D.P.input e
  else S.M e d S.left • S.D.P.unit e S.left
/-- The nonlinear initial value problem on the interval to the specified section. -/
def IVP (e d x : ℝ) (y : ℝ → Vec s) :=
  y S.start = S.data e d ∧ ∀ t ∈ uIcc S.start x,
    HasDerivAt y ((1/e) • S.D.field t (y t) e) t
/-- Selected actual flow value. There is no assumed continuation after a possible escape. -/
def y (e d x : ℝ) := (Classical.epsilon (S.IVP e d x)) x
/-- Existence, uniqueness and smooth dependence in log d and x through the section.
No differentiability with respect to ε is required. -/
def Lives (e d x : ℝ) :=
  S.start ≤ x ∧ S.IVP e d x (S.y e d) ∧
  (∀ Y, S.IVP e d x Y → EqOn Y (S.y e d) (Icc S.start x)) ∧
  SmoothNear (fun z : ℝ × ℝ => S.y e (d*Real.exp z.1) z.2) ({0} ×ˢ Icc S.start x)
/-- Actual first hit, indexed by t with the physical section X(t). -/
def Hit (e d t : ℝ) :=
  t ∈ Ioc (-S.T₁) S.T₁ ∧ S.Lives e d (S.D.X t) ∧ Arrives (S.y e d) S.δ S.start (S.D.X t)
/-- Existence and strict exclusion through the specified section, inclusive. -/
def NoHit (e d t : ℝ) :=
  S.Lives e d (S.D.X t) ∧ Stays (S.y e d) S.δ S.start (S.D.X t)
/-- A return by the given time, with no artificial cutoff at positive t. -/
def By (T e d : ℝ) := ∃ t ≤ T, S.Hit e d t
/-- End of the pre-hit experiment, possibly at the rightmost section. -/
def StopAt (e d t : ℝ) := S.Hit e d t ∨ (t = S.T₁ ∧ S.NoHit e d t)
/-- Variation in logarithmic input height. -/
def variation (e d x : ℝ) := deriv (fun r => S.y e (d*Real.exp r) x) 0
/-- Exact projected amplitude. -/
def m (e d x : ℝ) := S.D.P.dual e x (S.y e d x)
/-- Variation projected onto the same dual. -/
def j (e d x : ℝ) := S.D.P.dual e x (S.variation e d x)
/-- Complementary fast component. -/
def z (e d x : ℝ) := S.y e d x - S.m e d x • S.D.P.unit e x
/-- Complementary variation. -/
def z₁ (e d x : ℝ) := S.variation e d x - S.j e d x • S.D.P.unit e x
end Shot

namespace Shot
variable {s : ℕ} (S : Shot s)
/-- Actual transported direction and dual, and the complete linear-size identity (9.3). -/
def Ray (e C : ℝ) :=
  let P := S.D.P
  P.Linear e ∧ P.D e ≠ 0 ∧ 0 < S.dLin e ∧ S.data e (S.dLin e) = P.Y e S.start ∧
  ∀ t ∈ Icc (-S.T₁) S.T₁, let x := S.D.X t
    P.back e x (P.unit e x) ≠ 0 ∧ P.dual e x (P.unit e x) = 1 ∧ ‖P.unit e x‖ = 1 ∧
    e • deriv (P.unit e) x = P.A e x (P.unit e x) - P.linearRate e x • P.unit e x ∧
    e • deriv (P.dual e) x = P.linearRate e x • P.dual e x - (P.dual e x).comp (P.A e x) ∧
    |P.linearRate e x - P.lam x - e*P.transport x| ≤ C * e^2 ∧
    |S.D.projected e x - S.D.c| ≤ |S.D.c|/4 ∧
    ∀ d > 0, 0 < S.M e d x ∧
      S.M e d x = S.δ * d * P.R S.D.n e t * Real.exp (S.D.α*t^S.D.n/e)
/-- Exact projected equations, positivity, complement bounds and logarithmic derivatives. -/
def Point (e d x C : ℝ) :=
  let P := S.D.P
  let m := S.m e d x
  let j := S.j e d x
  let N := S.D.N x (S.y e d x) e
  let p := S.D.p
  let a := P.linearRate e x
  let c := S.D.projected e x
  0 < m ∧ 0 < j ∧ ‖S.z e d x‖ ≤ C*m^(p+1) ∧ ‖S.z₁ e d x‖ ≤ C*m^p*j ∧
  e * deriv (S.m e d) x = a*m + P.dual e x N ∧
  e • deriv (S.z e d) x = P.A e x (S.z e d x) + (N - P.dual e x N • P.unit e x) ∧
  |e * deriv (fun y => Real.log (S.m e d y)) x - a - c*m^p| ≤ C*m^(p+1) ∧
  |e * deriv (fun y => Real.log (S.j e d y)) x - a - ((p:ℝ)+1)*c*m^p| ≤ C*m^(p+1)
/-- For a shot from u, the incoming nonlinear and variational errors are exponentially small
in the linear normalization. For the direct shot the two initial values are exact. -/
def Entrance (e d C ξ : ℝ) :=
  S.NoHit e d (-S.T₁) ∧
  |S.m e d S.left / S.M e d S.left - 1| + |S.j e d S.left / S.M e d S.left - 1| ≤
    C * Real.exp (-ξ/e) ∧
  (S.fromU = false → S.m e d S.left = S.M e d S.left ∧ S.j e d S.left = S.M e d S.left ∧
    S.z e d S.left = 0 ∧ S.z₁ e d S.left = 0) ∧
  (S.fromU = true → ∀ x ∈ Icc S.start S.left, let P := S.D.P
    let L := (d/S.dLin e) • P.Y e x
    Real.exp (-P.S x/e) * (‖S.y e d x - L‖ + ‖S.variation e d x - L‖) ≤ C*Real.exp (-ξ/e))
/-- The estimates through the earlier of the first hit and X(T₁). -/
def Cone (e d C ξ : ℝ) :=
  S.Entrance e d C ξ ∧ (∃ t, S.StopAt e d t) ∧
    ∀ t, S.StopAt e d t → ∀ x ∈ Icc S.left (S.D.X t), S.Point e d x C
/-- Actual two derivative comparisons at a hit, using the full Euclidean norm. -/
def HitSigns (T e d C : ℝ) :=
  S.NoHit e d (-T) ∧ (S.D.c < 0 → S.NoHit e d T) ∧
    (0 < S.D.c → ∀ t ∈ Icc (-T) T, S.Hit e d t →
      Comparable C (deriv (fun z => ‖S.y e d (S.D.X z)‖) t) (1/e) ∧
      Comparable C (deriv (fun z => ‖S.y e (d*Real.exp z) (S.D.X t)‖) 0) (S.j e d (S.D.X t)))
end Shot

/-- Lemma 9.1 and the exclusion and variation assertions used for Corollary 9.6. -/
def ConeSpec : Prop :=
  ∀ s : ℕ, ∀ D : Feedback s, ∀ fromU, D.Admissible fromU →
    Shot.Outer D fromU fun S =>
      Allowance (fun e => |e * Real.log (S.dLin e)|) ∧
      (∀ ω₀, Allowance ω₀ → ∃ C > 0, ∃ ξ > 0, Small fun e =>
        S.Ray e C ∧ ∀ d, Wide ω₀ e d → S.Cone e d C ξ) ∧
      S.Inner fun T => ∀ ω₀, Allowance ω₀ → ∃ C > 0, Small fun e =>
        ∀ d, Wide ω₀ e d → S.HitSigns T e d C

/-! ## Accumulated mass and the exact shooting height -/
namespace Shot
variable {s : ℕ} (S : Shot s)
/-- Inner spatial scale w. -/
def w (e : ℝ) := e ^ (1/(S.D.n : ℝ))
/-- Tail localization length l. -/
def length (e d : ℝ) := (e*(logScale e + |Real.log d|)) ^ (1/(S.D.n : ℝ))
/-- Branch exponent θ. -/
def power := ((S.D.n : ℝ)-1)/S.D.p
/-- Error as a function of the localization length. -/
def errorAt (l : ℝ) :=
  l + l ^ S.power * (1 + if S.D.p = 1 then |Real.log l| else 0)
/-- E in (9.9). -/
def E (e d : ℝ) := S.errorAt (S.length e d)
/-- E₀ in Theorem 9.2. -/
def E₀ (e : ℝ) := S.errorAt (S.w (e*logScale e))
/-- Positive mass parameter G. -/
def G (e d : ℝ) :=
  (S.D.p : ℝ) * S.D.c * S.δ^S.D.p * d^S.D.p * S.w e/e
/-- Inner exponential. -/
def integrand (z : ℝ) := Real.exp (S.D.p * S.D.α * z^S.D.n)
/-- Accumulated mass up to the scaled point z. -/
def J (z : ℝ) := ∫ t in Iic z, S.integrand t
/-- Total mass, used as a finite real quantity only under Even n. -/
def Jinf := ∫ t, S.integrand t
/-- Comparison scale for the actual height when G stays in a positive compact range,
and conversely. The comparison constants are uniform over the permitted heights. -/
def HeightScale :=
  ∀ L ≥ 1, ∃ C > 0, Small fun e => ∀ d > 0,
    let h := e ^ (S.power/(S.D.n : ℝ))
    (Comparable L (S.G e d) 1 → Comparable C d h) ∧
    (Comparable L d h → Comparable C (S.G e d) 1)
/-- Exact finiteness and range tests. -/
def MassData :=
  S.HeightScale ∧ (∀ z, IntegrableOn S.integrand (Iic z) ∧ 0 < S.J z) ∧ StrictMono S.J ∧
  (Integrable S.integrand ↔ Even S.D.n) ∧
  (Even S.D.n → 0 < S.Jinf ∧ Tendsto S.J atTop (𝓝 S.Jinf)) ∧
  (Odd S.D.n → Tendsto S.J atTop atTop)
/-- Mass root. Its unique defining equation is required in the return regimes only. -/
def root (e d : ℝ) := Classical.epsilon fun t => S.G e d * S.J t = 1
/-- Exact shooting height. The minimal enlargement already contains this height.
The law below requires uniqueness throughout every enlarged range. -/
def target (e t : ℝ) :=
  Classical.epsilon fun d => d ∈ Icc (e^2) (1/e^2) ∧ S.Hit e d t
end Shot

namespace Shot
variable {s : ℕ} (S : Shot s)
/-- Exact decreasing quantity when c is positive. -/
def W (e d x : ℝ) := (S.M e d x / S.m e d x)^S.D.p
/-- Nonlinearity projected along the actual trajectory. -/
def coeffAlong (e d x : ℝ) :=
  S.D.P.dual e x (S.D.N x (S.y e d x) e) / S.m e d x^(S.D.p+1)
/-- (9.8) is imposed on the solution as a conclusion, through the first hit only. -/
def Identity (e d C ξ : ℝ) :=
  (S.fromU = false → S.W e d S.left = 1) ∧
  |S.W e d S.left - 1| ≤ C*Real.exp (-ξ/e) ∧
  ∀ t, S.StopAt e d t → ∀ x ∈ Icc S.left (S.D.X t),
    let a := S.coeffAlong e d x
    0 < S.W e d x ∧ S.D.c/2 ≤ a ∧
    |a - S.D.c| ≤ C*(|x-S.D.P.b| + e + S.m e d x) ∧
    deriv (S.W e d) x = -(S.D.p : ℝ)/e * (S.M e d x)^S.D.p * a ∧ deriv (S.W e d) x < 0
/-- Integrated comparison (I.2) on the stated inner window, truncated at the hit if earlier. -/
def Accumulation (e d B C : ℝ) :=
  B*S.length e d < S.T₁ ∧ ∀ t, |t| ≤ B*S.length e d → S.Hit e d t ∨ S.NoHit e d t →
    |S.W e d (S.D.X t) - (1 - S.G e d * S.J (t/S.w e))| ≤ C * S.E e d
end Shot

namespace Shot
variable {s : ℕ} (S : Shot s)
/-- The exact shooting comparisons, using the enlarged range and each actual observation time. -/
def Thresholds (T : ℝ) (ω₀ : ℝ → ℝ) (e : ℝ) :=
  ContDiffOn ℝ ∞ (S.target e) (Icc 0 T) ∧ StrictAntiOn (S.target e) (Icc 0 T) ∧
  ∀ t ∈ Icc (0 : ℝ) T, let a := S.target e t
    a ∈ Icc (e^2) (1/e^2) ∧ Wide ω₀ e a ∧ S.Hit e a t ∧
    derivWithin (S.target e) (Icc 0 T) t < 0 ∧
    ∀ d, Wide ω₀ e d → (S.Hit e d t ↔ d = a) ∧
      (S.By t e d ↔ a ≤ d) ∧ (S.NoHit e d t ↔ d < a)
/-- Uniform relative approximation (9.12), separate from the comparison. -/
def Tune (T e C : ℝ) :=
  ∀ t ∈ Icc (0 : ℝ) T,
    let den := S.D.p * S.D.c * S.δ^S.D.p * S.J (t/S.w e)
    let approx := e^(1 - 1/(S.D.n : ℝ)) / den
    0 < den ∧ 0 < approx ∧ |S.target e t ^ S.D.p / approx - 1| ≤ C*S.E₀ e
end Shot

namespace Shot
variable {s : ℕ} (S : Shot s)
/-- Mass approximation for odd contact and even contact with a fixed positive margin. -/
def MassRoot (T e d C : ℝ) :=
  let z := S.root e d
  S.G e d * S.J z = 1 ∧ (∀ r, S.G e d * S.J r = 1 → r = z) ∧
  ∃ t ∈ Ioc (-T) T, S.Hit e d t ∧ |t| ≤ C * S.length e d ∧
    |S.G e d * S.J (t/S.w e) - 1| ≤ C * S.E e d ∧
    |t/S.w e - z| ≤ C * S.E e d / (1 + |z|^(S.D.n-1))
/-- Logarithmic tail formula (9.11) with the full denominator. -/
def Mills (e d C : ℝ) :=
  let z := S.root e d
  let p := S.D.p
  let n := S.D.n
  let a := S.D.α
  let den := (n:ℝ) * p * |a| * |z|^(n-1)
  0 < S.G e d ∧ 0 < den ∧
    |Real.log (S.G e d) + p*a*z^n - Real.log den| ≤ C/|z|^n
/-- One comparison constant for both tails and every allowed sequence. -/
def Tails (ω₀ : ℝ → ℝ) :=
  ∃ C > 0, ∀ e d : ℕ → ℝ, NullSeq e → (∀ᶠ i in atTop, RangeD ω₀ (e i) (d i)) →
    let mass := fun i => S.G (e i) (d i)
    let root := fun i => S.root (e i) (d i)
    (Tendsto mass atTop atTop → Tendsto root atTop atBot ∧
      ∀ᶠ i in atTop, S.Mills (e i) (d i) C) ∧
    (Odd S.D.n → Tendsto mass atTop (𝓝 0) → Tendsto root atTop atTop ∧
      ∀ᶠ i in atTop, S.Mills (e i) (d i) C)
/-- Critical mass with a hit implies departure to the positive scaled tail. -/
def CriticalTail (T : ℝ) (ω₀ : ℝ → ℝ) :=
  ∀ e d t : ℕ → ℝ, NullSeq e →
    (∀ᶠ i in atTop, Wide ω₀ (e i) (d i) ∧ t i ≤ T ∧ S.Hit (e i) (d i) (t i)) →
    Tendsto (fun i => S.G (e i) (d i) * S.Jinf) atTop (𝓝 1) →
    Tendsto (fun i => t i / S.w (e i)) atTop atTop
/-- All regimes of Theorem 9.2, after fixing T₁, δ, T₀ and the height allowance. -/
def MassLaw (T : ℝ) (ω₀ : ℝ → ℝ) :=
  S.MassData ∧ S.Tails ω₀ ∧
  (∃ C > 0, ∃ ξ > 0, Small fun e => S.Ray e C ∧ ∀ d, RangeD ω₀ e d →
    S.Cone e d C ξ ∧ S.HitSigns T e d C ∧ S.Identity e d C ξ) ∧
  (∀ᶠ B in atTop, ∃ C > 0, Small fun e => ∀ d, RangeD ω₀ e d → S.Accumulation e d B C) ∧
  (∀ κ > 0, ∃ C > 0, Small fun e => ∀ d, RangeD ω₀ e d →
    (Odd S.D.n ∨ (Even S.D.n ∧ 1+κ ≤ S.G e d*S.Jinf) → S.MassRoot T e d C) ∧
    (Even S.D.n → S.G e d*S.Jinf ≤ 1-κ → S.NoHit e d T)) ∧
  (Even S.D.n → S.CriticalTail T ω₀ ∧
    ∃ C > 0, Small fun e => S.Thresholds T ω₀ e ∧ S.Tune T e C)
end Shot

/-- Theorem 9.2 and the mass and threshold part of Corollary 9.6. -/
def MassSpec : Prop :=
  ∀ s : ℕ, ∀ D : Feedback s, ∀ fromU, D.Admissible fromU → 0 < D.c →
    Shot.Outer D fromU fun S => S.Inner fun T => ∀ ω₀, Allowance ω₀ → S.MassLaw T ω₀

/-! The following are the only intentional holes in this module. -/

/-- Lemma 9.1, including the upstream case of Corollary 9.6. Unproved statement for review. -/
theorem nonlinearEntry : ConeSpec := by sorry

/-- Theorem 9.2, including the upstream case of Corollary 9.6. Unproved statement for review. -/
theorem nonlinearMass : MassSpec := by sorry

end ReturnLaws
end
