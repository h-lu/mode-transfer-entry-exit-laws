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
/-- Full displaced linearization (2.7). -/
def A (X : ℝ → ℝ) (δ e x : ℝ) := P.lin x (P.star X δ e) e
/-- Actual IVP on the stopped half-line, its limit, and the derivative at zero. -/
def EntryData (X : ℝ → ℝ) (δ ρ : ℝ) : Prop :=
  (∀ e ∈ Icc 0 ρ, P.EntryIVP X δ e (P.layer X δ e) ∧
    Tendsto (P.layer X δ e).1 atTop (𝓝 (P.star X δ e))) ∧
  ContDiffOn ℝ ∞ (P.star X δ) (Icc 0 ρ) ∧ P.star X δ 0 = P.w₀ ∧
  HasDerivWithinAt (P.star X δ) (P.shift δ) (Ici 0) 0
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

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The fixed-data case of the hypotheses, with vacuous parameter dependence. -/
def Fixed := Family ({0} : Set (Vec 0)) (fun _ => P)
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
end Graded

/-- Index of the unique interior cut in the physical applications of §§6–7. -/
def onlyCut : Fin 1 := Fin.last 0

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
end Window

/-! ## Exterior line transport and ordered conversion at the windows -/
namespace Window
variable {g : ℕ}
/-- All pair intervals and no other loss of an isolated leading real line. -/
def Arrangement (F : ℝ → Op g) (ws : List (Window g)) :=
  ws.Pairwise (fun W Z => W.b < Z.a) ∧ (∀ W ∈ ws, W.Hyp F) ∧
    ∀ t, (∀ W ∈ ws, t ∉ Icc W.l W.r) → Leader (F t) (absc (F t)) 0
end Window

/-! ## Fixed leading chains, (7.1)–(7.4) -/

/-- Reduction degree of the signed single-chain problem. -/
def chainOrder (k m : ℕ) := 6*(k+m+1)
/-- Spatial exponent for the closing term. -/
def exponent (k m : ℕ) : ℝ := (m : ℝ)/k
/-- Signed-chain scale, with no varying unfolding parameter. -/
def chainScale (k m : ℕ) (e : ℝ) : Scale 0 := ⟨e, e ^ exponent k m, 0⟩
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
/-- Real action. -/
def Jplus (m : ℕ) := ∫ t, G.positive m t - G.envelope t
/-- Rotation angle for the complex action. -/
def rotation (m : ℕ) : ℝ := if G.corner m < 0 then 2*Real.pi/k else 0
end Graded

namespace Passage
variable {n d k : ℕ} (P : Passage n d 1)
/-- The exact displaced linearization on the single interior cut, at fixed data. -/
def Aligned (X : ℝ → ℝ) (δ : ℝ) (G : Graded n k 0) :=
  ∃ r > 0, ∀ e ∈ Icc 0 r, EqOn (G.A 0 e) (P.A X δ e) (Icc (P.left onlyCut) (P.right onlyCut))
end Passage

namespace Graded
variable {n k : ℕ} (G : Graded n k 0)
/-- Positive corner, or negative corner with the actual cosine bounded away from zero. -/
def AwayFromZeros (m : ℕ) (β e : ℝ) (W : Window k) :=
  0 < G.corner m ∨ (G.corner m < 0 ∧ G.OnePair m W ∧
    β ≤ |Real.cos (G.angle m W e/(chainScale k m e).η)|)
/-- Constant slopes with no entries of E except the indicated ε corner. -/
def Pure (m : ℕ) (u v : ℝ) :=
  m = 1 ∧ ∀ x ∈ Icc u v, G.D₀ x = G.D₀ G.c ∧
    ∀ e : ℝ, G.star (chainOrder k m) 0 e x - G.star (chainOrder k m) 0 0 x =
      (e * G.corner m) • outer (axis G.hi) (coordinate G.lo)
end Graded

/-- Equation (7.13), its signs, and the pure k = 4 logarithmic delay at entrance order zero. -/
def MotionSpec : Prop :=
  ∀ n d k m : ℕ, ∀ P : Passage n d 1, P.Fixed →
    ∃ ρ > 0, P.Chart ρ ∧ ∀ X, Stop X ρ → Small fun δ =>
      (∃ r > 0, P.EntryData X δ r) ∧ P.JetData X δ ∧ ∀ G : Graded n k 0,
      P.Aligned X δ G → G.Chain m (P.left onlyCut) (P.right onlyCut) →
      ∀ j : ℕ, (∃ β > 0, P.Order X δ j β) →
      ∀ W : Window k, ∀ β > 0, ∃ C > 0, ∀ tol > 0, Small fun e =>
        G.AwayFromZeros m β e W →
        let S := chainScale k m e
        let L := P.lam P.b
        ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ e x Y ∧ Outward Y.y x ∧
          |x - P.b + G.Jplus m * Real.cos (G.rotation m) / L * S.α^2| ≤ tol*S.α^2 ∧
          (0 < G.corner m → x < P.b) ∧
          (G.corner m < 0 → k = 3 → P.b < x) ∧
          (G.corner m < 0 → 5 ≤ k → x < P.b) ∧
          (G.corner m < 0 → k = 4 → j = 0 → G.Pure m (P.left onlyCut) (P.right onlyCut) →
            |x - P.b - 3*e*logScale e/(4*L)| ≤ C*e)

/-! The following are the only intentional holes in this module. -/

/-- Equation (7.13) and the adjacent pure k = 4 limit. Unproved statement for review. -/
theorem nonresonantMotion : MotionSpec := by sorry

end ReturnLaws
end
