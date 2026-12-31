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
/-- Linearization at the indicated displaced slow coordinate. -/
def lin (x : ℝ) (w : Vec d) (e : ℝ) := fderiv ℝ (fun y => P.F x w y e) 0
/-- Leading-order linearization computed directly on the supplied reduced orbit. -/
def A₀ (x : ℝ) : Op n :=
  fderiv ℝ (fun y => (P.g x (P.z₀ x) y 0)⁻¹ • P.Q x (P.z₀ x) y 0) 0
/-- Unperturbed leading real part and its accumulated growth. -/
def lam (x : ℝ) := absc (P.A₀ x)
/-- Integral of the unperturbed rate. -/
def S (x : ℝ) := ∫ t in P.a..x, P.lam t
/-- Integral using the current normalization, with no spectral approximation inside the cuts. -/
def action (e x : ℝ) := ∫ t in P.a..x, P.rate e t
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
/-- Fixed-section assumptions (2.3)–(2.5), including initial transients and the secondary budget. -/
def Admissible (γ : ℝ) : Prop :=
  P.EntrySide γ ∧ P.u < P.b ∧ P.b < P.v ∧
  (∀ x ∈ Ioo P.u P.b, P.S x < 0) ∧ P.S P.b = 0 ∧
  SmoothNear P.ν (Icc P.u P.v) ∧ ∀ x ∈ Icc P.u P.v,
    0 < P.lam x ∧ P.ν x < P.lam x - γ ∧
    (∀ z : ℂ, (cp (P.A₀ x)).eval z = 0 → z ≠ (P.lam x : ℂ) → z.re < P.ν x - γ) ∧
    P.S P.u + (∫ t in P.u..x, P.ν t) < -γ
/-- Smooth physical fields on an open neighborhood of the family of compact reduced orbits.
Only nonnegative ε is used for invariance and positive speed. -/
def Fields (K : Set (Vec q)) (D : Vec q → Passage n d m) : Prop :=
  ∃ U : Set (Vec q × ℝ × Vec d × Vec n × ℝ), IsOpen U ∧
    (∀ i ∈ K, ∀ x ∈ Icc (D i).a (D i).v, (i,x,(D i).z₀ x,0,0) ∈ U) ∧
    ContDiffOn ℝ ∞ (fun (i,x,z,y,e) => ((D i).g x z y e,(D i).H x z y e,(D i).Q x z y e)) U ∧
    ∀ i ∈ K, ∀ x z y e, 0 ≤ e → (i,x,z,y,e) ∈ U →
      0 < (D i).g x z y e ∧ (y = 0 → (D i).Q x z y e = 0)
/-- Real integrable normalizations agreeing with λ off the closed cuts, uniformly in L¹. -/
def Rates (K : Set (Vec q)) (D : Vec q → Passage n d m) : Prop :=
  ∀ tol > 0, Small fun e => ∀ i ∈ K, let A := D i
    IntervalIntegrable (A.rate e) volume A.a A.v ∧
    (∀ x ∈ Icc A.a A.v, (∀ j, x ∉ Icc (A.left j) (A.right j)) → A.rate e x = A.lam x) ∧
    (∫ t in A.a..A.v, |A.rate e t - A.lam t|) ≤ tol
/-- Uniform version. A singleton gives fixed data. The cuts are fixed and b is current. -/
def Family (K : Set (Vec q)) (D : Vec q → Passage n d m) : Prop :=
  IsCompact K ∧ Fields K D ∧ Rates K D ∧
  ContinuousOn (fun i => ((D i).a,(D i).w₀,(D i).θ,(D i).u,(D i).b,(D i).v)) K ∧
  (∀ i ∈ K, ∀ j ∈ K, (D i).left = (D j).left ∧ (D i).right = (D j).right) ∧
  ∃ γ > 0, ∀ i ∈ K, (D i).Admissible γ
/-- A genuinely valid smooth chart on a tube about the zero section. -/
def Chart (ρ : ℝ) : Prop :=
  SmoothNear (fun z : ℝ × Vec d × ℝ => P.Z z.1 z.2.1 z.2.2)
    (Icc P.a P.v ×ˢ Metric.closedBall P.w₀ ρ ×ˢ Icc 0 ρ) ∧
  ∀ w ∈ Metric.closedBall P.w₀ ρ, ∀ e ∈ Icc 0 ρ,
    P.ChartPath w e P.v (fun x => P.Z x w e) ∧
    ∀ x ∈ Icc P.a P.v, let L := fderiv ℝ (fun z => P.Z x z e) w
      InversePair L L.inverse ∧ (e = 0 → w = P.w₀ → P.Z x w e = P.z₀ x) ∧
      P.F x w 0 e = 0 ∧ P.G x w 0 e = 0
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
/-- Genuine continuation and strict tube exclusion through h. -/
def Excludes (δ e h : ℝ) :=
  ∃ Y, P.Travels δ e h Y ∧ Enters Y.y P.a δ ∧ Inside Y.y δ P.a h
/-- Radius hit at x, with the entire prehistory. -/
def Hits (δ e x : ℝ) (Y : Track n d) :=
  P.Travels δ e x Y ∧ First Y.y δ P.a x
end Passage

/-! ## The two nonlinear end layers, Construction 2.2 -/

/-- A smooth offset from a, stopped inside a short attracting interval. -/
def Stop (X : ℝ → ℝ) (ρ : ℝ) : Prop :=
  SmoothNear X (Ici 0) ∧ MapsTo X (Ici 0) (Icc 0 ρ) ∧
  (∃ l > 0, EqOn X id (Icc 0 l)) ∧ (∃ z, ∀ᶠ t in atTop, X t = z)

/-- Entrance path on the whole forward half-line. -/
abbrev EntryPath (n d : ℕ) := (ℝ → Vec d) × (ℝ → Vec n)
/-- Frozen exit trajectory and its time of first hit. -/
abbrev ExitPath (n : ℕ) := (ℝ → Vec n) × ℝ

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The continuation from the prescribed incident vector, including e = 0. -/
def EntryIVP (X : ℝ → ℝ) (δ e : ℝ) (Y : EntryPath n d) :=
  Y.1 0 = P.w₀ ∧ Y.2 0 = δ • P.θ ∧ ∀ s ≥ 0, let x := P.a + X (e*s)
    HasDerivAt Y.1 (e • P.G x (Y.1 s) (Y.2 s) e) s ∧ HasDerivAt Y.2 (P.F x (Y.1 s) (Y.2 s) e) s
/-- Selected continued trajectory, checked in EntryData. -/
def layer (X : ℝ → ℝ) (δ e : ℝ) := Classical.epsilon (P.EntryIVP X δ e)
/-- Frozen entrance, independent of how the continued path is stopped. -/
def frozen (δ : ℝ) := (P.layer (fun _ => 0) δ 0).2
/-- The true displacement after exhaustion of the entry transient. -/
def star (X : ℝ → ℝ) (δ e : ℝ) := limUnder atTop (P.layer X δ e).1
/-- Frozen incident projection. -/
def incident (δ : ℝ) :=
  limUnder atTop fun s => Real.exp (-P.lam P.a*s) * P.l P.a (P.frozen δ s)
/-- First slow displacement. -/
def shift (δ : ℝ) := ∫ s in Ici (0 : ℝ), P.G P.a P.w₀ (P.frozen δ s) 0
/-- Zeroth clock rate. -/
def k₀ (x : ℝ) := P.k x P.w₀ 0 0
/-- Entrance contribution to the clock. -/
def Jin (δ : ℝ) := ∫ s in Ici (0 : ℝ), (P.k P.a P.w₀ (P.frozen δ s) 0 - P.k₀ P.a)
/-- Full displaced linearization (2.7). -/
def A (X : ℝ → ℝ) (δ e x : ℝ) := P.lin x (P.star X δ e) e
/-- Includes the derivative in the displaced slow direction. -/
def A₁ (δ x : ℝ) :=
  deriv (P.lin x P.w₀) 0 + fderiv ℝ (fun w => P.lin x w 0) P.w₀ (P.shift δ)
/-- Full first clock correction. -/
def k₁ (δ x : ℝ) :=
  deriv (P.k x P.w₀ 0) 0 + fderiv ℝ (fun w => P.k x w 0 0) P.w₀ (P.shift δ)
/-- Signed frozen exit (2.8), with an absolute quadratic tail estimate. -/
def FrozenExit (δ p σ : ℝ) (Z : ExitPath n) : Prop :=
  (∀ s ≤ Z.2, HasDerivAt Z.1 (P.F p P.w₀ (Z.1 s) 0) s) ∧
  (fun s => Z.1 s - (σ * Real.exp (P.lam p*s)) • P.r p) =O[atBot]
    (fun s => Real.exp (2*P.lam p*s)) ∧
  ‖Z.1 Z.2‖ = δ ∧ ∀ s < Z.2, ‖Z.1 s‖ < δ
/-- Exit orbit and signed hitting time selected by the frozen problem. -/
def out (δ p σ : ℝ) := Classical.epsilon (P.FrozenExit δ p σ)
/-- Frozen displacement at exit. -/
def shiftOut (δ p σ : ℝ) :=
  let Z := P.out δ p σ
  ∫ s in Iic Z.2, P.G p P.w₀ (Z.1 s) 0
/-- Frozen clock correction at exit. -/
def Jout (δ p σ : ℝ) :=
  let Z := P.out δ p σ
  ∫ s in Iic Z.2, (P.k p P.w₀ (Z.1 s) 0 - P.k₀ p)
/-- Actual IVP on the stopped half-line, its limit, and the derivative at zero. -/
def EntryData (X : ℝ → ℝ) (δ ρ : ℝ) : Prop :=
  (∀ e ∈ Icc 0 ρ, P.EntryIVP X δ e (P.layer X δ e) ∧
    Tendsto (P.layer X δ e).1 atTop (𝓝 (P.star X δ e))) ∧
  ContDiffOn ℝ ∞ (P.star X δ) (Icc 0 ρ) ∧ P.star X δ 0 = P.w₀ ∧
  HasDerivWithinAt (P.star X δ) (P.shift δ) (Ici 0) 0
end Passage

/-! ## The product and the signed residual, Constructions 2.3 and 2.4 -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- First transport correction. Eigenvectors are only differentiated on regular pieces. -/
def transport (δ x : ℝ) := P.l x (P.A₁ δ x (P.r x)) - P.l x (deriv P.r x)
/-- Transport from u to a terminal test section. -/
def carry (δ x : ℝ) := Real.exp (∫ t in P.u..x, P.transport δ t)
/-- Scalar version of (2.15), by the equivalent formula just below it. -/
def product (δ E : ℝ) (D : Fin m → ℝ) (x : ℝ) :=
  E * Real.exp (∫ t in P.regularSet ∩ Icc P.a P.u, P.transport δ t) *
    (∏ i, D i) * P.carry δ x
end Passage

/-! ## The root, sign, first hit and clock in Theorem 2.5 -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The root equation with the nonzero guard and the precise closed domain. -/
def Join (e : ℝ) (L : ℝ → ℝ) (p : ℝ) :=
  p ∈ Icc P.u P.v ∧ L p ≠ 0 ∧ P.action e p = -e * Real.log |L p|
/-- The physical time approximation from the two end passages. -/
def clock (δ e p σ : ℝ) :=
  (∫ t in P.a..p, P.k₀ t)/e + P.k₀ p * (P.out δ p σ).2 +
  (∫ t in P.a..p, P.k₁ δ t) + P.Jin δ + P.Jout δ p σ
/-- Hit estimates. Position and clock have separately specified absolute error scales. -/
def Accuracy (δ e p σ rx rt C x : ℝ) (Y : Track n d) : Prop :=
  let Z := P.out δ p σ
  |x - p - e*Z.2| ≤ C*rx ∧ ‖Y.y x - Z.1 Z.2‖ ≤ C*e ∧
  ‖Y.w x - P.w₀ - e • (P.shift δ + P.shiftOut δ p σ)‖ ≤ C*e^2 ∧
  P.z e Y x = P.Z x (Y.w x) e ∧ |Y.T x - P.clock δ e p σ| ≤ C*rt
/-- Full conclusion at a log root. The auxiliary condition can express convergence of p. -/
def HitLaw (δ e : ℝ) (L : ℝ → ℝ) (rx rt C : ℝ) (extra : ℝ → Prop) : Prop :=
  ∃ p, P.Join e L p ∧ (∀ t, P.Join e L t → t = p) ∧ extra p ∧
    ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ e x Y ∧ Outward Y.y x ∧
      P.Accuracy δ e p (sgn (L p)) rx rt C x Y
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
/-- Selected formal solution. The weak-incidence statement establishes its validity. -/
def dual (X : ℝ → ℝ) (δ : ℝ) := Classical.epsilon (P.Dual X δ)
/-- Nonlinear remainder from the actual stopped solution and the displaced linearization. -/
def remainder (X : ℝ → ℝ) (δ e s : ℝ) :=
  let Z := P.layer X δ e
  let x := P.a + X (e*s)
  P.F x (Z.1 s) (Z.2 s) e - P.A X δ e x (Z.2 s)
/-- The integrand of (3.13), with the current scalar rate inside the integrating factor. -/
def integrand (X : ℝ → ℝ) (δ : ℝ) (R : DualSeries n) (j : ℕ) (e s : ℝ) :=
  let x := fun t => P.a + X (e*t)
  let b := fun t => trunc j (fun i => R.α i (x t)) e
  Real.exp (-(∫ t in (0 : ℝ)..s, b t)) *
    (trunc j (fun i => R.row i (x s)) e) (P.remainder X δ e s)
/-- Full expression before taking a Taylor coefficient. -/
def seriesValue (X : ℝ → ℝ) (δ : ℝ) (R : DualSeries n) (j : ℕ) (e : ℝ) :=
  (trunc j (fun i => R.row i P.a) e) (δ • P.θ) +
    ∫ s in Ici (0 : ℝ), P.integrand X δ R j e s
/-- The signed incident coefficient of order i, including all nonlinear terms. -/
def E (X : ℝ → ℝ) (δ : ℝ) (i : ℕ) :=
  coeff i (P.seriesValue X δ (P.dual X δ) i)
/-- Fixed first order with a uniform nonvanishing margin for its coefficient. -/
def Order (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) (β : ℝ) :=
  (∀ i < j, P.E X δ i = 0) ∧ β ≤ |P.E X δ j|
/-- Effective incident scalar at the current parameter. -/
def incidentAt (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) (e : ℝ) := e^j * P.E X δ j
end Passage

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The jets exist and are independent of every sufficiently long truncation. -/
def JetData (X : ℝ → ℝ) (δ : ℝ) :=
  P.Dual X δ (P.dual X δ) ∧ P.E X δ 0 = P.incident δ ∧
  ∀ R, P.Dual X δ R →
    (∀ j, ∃ r > 0, ContDiffOn ℝ ∞ (P.seriesValue X δ R j) (Icc 0 r) ∧
      ∀ e ∈ Icc 0 r, IntegrableOn (P.integrand X δ R j e) (Ici 0)) ∧
    ∀ i j, i ≤ j → coeff i (P.seriesValue X δ R j) = P.E X δ i
end Passage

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

namespace Graded
variable {n g q : ℕ} (G : Graded n g q)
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

/-- Index of the unique interior cut in the physical applications of §§6–7. -/
def onlyCut : Fin 1 := Fin.last 0

/-! ## Application to a single physical cut -/
namespace Passage
variable {n d : ℕ} (P : Passage n d 1)
/-- At the current ε, replace only the rate on the cut. Outside it use the current λ. -/
def withCut (f : ℝ → ℝ) : Passage n d 1 :=
  { P with rate := fun _ x => if x ∈ Icc (P.left onlyCut) (P.right onlyCut) then f x else P.lam x }
/-- Insert a full physical matrix between the original unit-column and dual tests. -/
def substitute (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) (e : ℝ) (M : Op n) :=
  P.product δ (P.incidentAt X δ j e) (fun _ => P.l (P.right onlyCut) (M (P.r (P.left onlyCut))))
end Passage

namespace Graded
variable {n g q d : ℕ} (G : Graded n g q)
/-- Agreement of the entire displaced linearization with the local model, including ε = 0. -/
def Coupled (K : Set (Vec q)) (D : Vec q → Passage n d 1) (X : ℝ → ℝ) (δ u v : ℝ) :=
  ∃ r > 0, ∀ ξ ∈ K, ‖ξ‖ < r → let P := D ξ
    P.left onlyCut = u ∧ P.right onlyCut = v ∧ ∀ e ∈ Icc 0 r, EqOn (G.A ξ e) (P.A X δ e) (Icc u v)
/-- Fixed endpoints inside the compact ranges used for uniform estimates. -/
def margin (u v : ℝ) := min (G.c-u) (v-G.c)
end Graded

namespace Graded
variable {n g q d : ℕ} (G : Graded n g q)
/-- All current parameters satisfying the fixed finite-order condition with lower bound β. -/
def Current (k : ℕ) (K : Set (Vec q)) (D : Vec q → Passage n d 1) (X : ℝ → ℝ)
    (δ : ℝ) (j : ℕ) (β ζ L : ℝ) (P : Scale q → Passage n d 1 → Prop) :=
  ∃ r > 0, ∀ S : Scale q, G.ScaleOK k ζ L S → S.e < r → ‖S.ξ‖ < r → S.ξ ∈ K →
    (D S.ξ).Order X δ j β → P S (D S.ξ)
/-- Corollary 6.6 at a fixed truncation. Uniform tests on sublevel sets, on sets with
strict slack below K, and on the upper tail of the extended loss. -/
def ExitLaw (k : ℕ) (K : Set (Vec q)) (D : Vec q → Passage n d 1) (X : ℝ → ℝ)
    (δ : ℝ) (j : ℕ) (β ζ L u v R₀ C₀ depth R CK : ℝ) :=
  let current := G.Current k K D X δ j β ζ L
  let T := fun S => G.tested k R₀ C₀ S u v
  (∀ M : ℝ, ∀ tol > 0, current fun S P => loss S.η (T S) ≤ ↑M →
    T S ≠ 0 ∧ ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ S.e x Y ∧ Outward Y.y x ∧
      |x - P.b - S.α^2 / P.lam P.b * (-S.η * Real.log (|T S|) - G.change k S)| ≤ tol*S.α^2) ∧
  (∀ κ > 0, ∃ C > 0, current fun S P => loss S.η (T S) ≤ ↑(depth-κ) →
    let Q := P.withCut (G.plusRate k R₀ C₀ S)
    let M := G.approx k R₀ C₀ R CK S u v
    Q.HitLaw δ S.e (Q.substitute X δ j S.e M) (S.e*S.η) S.η C (fun _ => True)) ∧
  ∀ A : ℝ, ∃ M : ℝ, current fun S P => ↑M < loss S.η (T S) →
    P.b + A*S.α^2 ∈ Ioo P.u P.v ∧ P.Excludes δ S.e (P.b + A*S.α^2)
end Graded

/-- Physical part of Corollary 6.6 with the same integral for (6.15), (6.17) and (6.18). -/
def GradedExitSpec : Prop :=
  ∀ n g q d k : ℕ, 3 ≤ k →
  ∀ (K : Set (Vec q)) (D : Vec q → Passage n d 1), Passage.Family K D →
    ∃ ρ > 0, (∀ i ∈ K, (D i).Chart ρ) ∧ ∀ X, Stop X ρ → Small fun δ =>
      (∃ r > 0, ∀ i ∈ K, (D i).EntryData X δ r ∧ (D i).JetData X δ) ∧
      ∀ (G : Graded n g q) (u v : ℝ), G.Short k u v → G.Coupled K D X δ u v →
      ∀ j : ℕ, ∀ β > 0, ∀ ζ L, ScaleRange k ζ L →
        ∀ᶠ R₀ in atTop, 0 < R₀ ∧ ∀ᶠ C₀ in atTop, 0 < C₀ ∧
          ∀ depth > 0, ∃ R CK,
            G.Precision k u v (G.margin u v) ζ L R₀ C₀ depth R CK ∧
            G.ExitLaw k K D X δ j β ζ L u v R₀ C₀ depth R CK

/-! The following are the only intentional holes in this module. -/

/-- Corollary 6.6, the physical return and loss alternatives. Unproved statement for review. -/
theorem gradedExit : GradedExitSpec := by sorry

end ReturnLaws
end
