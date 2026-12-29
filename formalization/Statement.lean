module

public import Mathlib

/-! All definitions and proposition types for the statement candidate. No paper theorem is proved here. -/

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
/-- Exclusion after the entrance, including the observation section. -/
def Inside (y : ℝ → E) (δ a b : ℝ) := ∀ x ∈ Ioc a b, ‖y x‖ < δ
/-- First hit from the prescribed sphere. The derivative may vanish. -/
def First (y : ℝ → E) (δ a x : ℝ) : Prop :=
  Enters y a δ ∧ a < x ∧ ‖y x‖ = δ ∧ ∀ s ∈ Ioo a x, ‖y s‖ < δ
/-- A transverse outward hit. -/
def Outward (y : ℝ → E) (x : ℝ) := 0 < deriv (fun t => ‖y t‖) x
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
/-- Canonical restriction to the pre-terminal section. Existence is asserted separately. -/
def incoming (δ e : ℝ) : Track n d := Classical.epsilon (P.Travels δ e P.u)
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
/-- Existence, convergence, and the fixed-radius expansion of the frozen entrance. -/
def FrozenData (δ C : ℝ) : Prop :=
  let y := P.frozen δ
  P.EntryIVP (fun _ => 0) δ 0 (P.layer (fun _ => 0) δ 0) ∧
  Enters y 0 δ ∧ (∀ s > 0, ‖y s‖ < δ) ∧
  Tendsto (fun s => Real.exp (-P.lam P.a*s) * P.l P.a (y s)) atTop (𝓝 (P.incident δ)) ∧
  IntegrableOn (fun s => P.G P.a P.w₀ (y s) 0) (Ici 0) ∧
  IntegrableOn (fun s => P.k P.a P.w₀ (y s) 0 - P.k₀ P.a) (Ici 0) ∧
  |P.incident δ - δ * P.l P.a P.θ| ≤ C * δ^2 ∧
  ∃ γ > 0, ∀ s ≥ 0, ‖Real.exp (-P.lam P.a*s) • y s - P.incident δ • P.r P.a‖ ≤ C * Real.exp (-γ*s)
/-- Actual IVP on the stopped half-line, its limit, and the derivative at zero. -/
def EntryData (X : ℝ → ℝ) (δ ρ : ℝ) : Prop :=
  (∀ e ∈ Icc 0 ρ, P.EntryIVP X δ e (P.layer X δ e) ∧
    Tendsto (P.layer X δ e).1 atTop (𝓝 (P.star X δ e))) ∧
  ContDiffOn ℝ ∞ (P.star X δ) (Icc 0 ρ) ∧ P.star X δ 0 = P.w₀ ∧
  HasDerivWithinAt (P.star X δ) (P.shift δ) (Ici 0) 0
/-- Existence and uniqueness up to first hit of the frozen outgoing orbit for both signs. -/
def ExitData (δ C : ℝ) :=
  ∀ p ∈ Icc P.u P.v, ∀ σ : ℝ, |σ| = 1 → let Z := P.out δ p σ
    P.FrozenExit δ p σ Z ∧ Outward Z.1 Z.2 ∧ Z.2 < 0 ∧
    |Z.2 - Real.log δ / P.lam p| ≤ C * δ ∧
    (∀ W, P.FrozenExit δ p σ W → W.2 = Z.2 ∧ EqOn W.1 Z.1 (Iic Z.2)) ∧
    IntegrableOn (fun s => P.G p P.w₀ (Z.1 s) 0) (Iic Z.2) ∧
    IntegrableOn (fun s => P.k p P.w₀ (Z.1 s) 0 - P.k₀ p) (Iic Z.2)
end Passage

/-! ## The product and the signed residual, Constructions 2.3 and 2.4 -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- Actual normalized evolution V*. -/
def V (X : ℝ → ℝ) (δ e : ℝ) := normEvol (P.A X δ e) (P.rate e) e
/-- First transport correction. Eigenvectors are only differentiated on regular pieces. -/
def transport (δ x : ℝ) := P.l x (P.A₁ δ x (P.r x)) - P.l x (deriv P.r x)
/-- Regular leading transport between two sections. -/
def regularMap (δ x t : ℝ) :=
  Real.exp (∫ s in t..x, P.transport δ s) • outer (P.r x) (P.l t)
/-- Scalar crossed through every mode in the indicated interval. -/
def factor (X : ℝ → ℝ) (δ e : ℝ) (i : Fin m) :=
  P.l (P.right i) (P.V X δ e (P.right i) (P.left i) (P.r (P.left i)))
/-- Transport from u to a terminal test section. -/
def carry (δ x : ℝ) := Real.exp (∫ t in P.u..x, P.transport δ t)
/-- Scalar version of (2.15), by the equivalent formula just below it. -/
def product (δ E : ℝ) (D : Fin m → ℝ) (x : ℝ) :=
  E * Real.exp (∫ t in P.regularSet ∩ Icc P.a P.u, P.transport δ t) *
    (∏ i, D i) * P.carry δ x
/-- Product using the exact tested transfers. -/
def K (X : ℝ → ℝ) (δ e E : ℝ) := P.product δ E (P.factor X δ e)
/-- Matrix version of Construction 2.3, with each new map multiplied on the left.
The empty list gives the single regular transport. -/
def orderedMap (δ : ℝ) (D : Fin m → ℝ) (x : ℝ) :=
  let step := fun (p : ℝ × Op n) (j : Fin m) =>
    let across := D j • outer (P.r (P.right j)) (P.l (P.left j))
    (P.right j, across * P.regularMap δ (P.left j) p.1 * p.2)
  let result := (List.ofFn (fun i : Fin m => i)).foldl step (P.a, (1 : Op n))
  P.regularMap δ x result.1 * result.2
/-- The rank-one product gives the scalar test, and changing normalization cancels
against the action in the physical product. The unstarred rate is λ. -/
def ProductData (X : ℝ → ℝ) (δ e : ℝ) :=
  let D := P.factor X δ e
  let plain := fun j => P.l (P.right j)
    (normEvol (P.A X δ e) P.lam e (P.right j) (P.left j) (P.r (P.left j)))
  ∀ x ∈ Icc P.u P.v, ∀ E,
    P.K X δ e E x = E * P.l x (P.orderedMap δ D x (P.r P.a)) ∧
    Real.exp (P.action e x/e) * P.K X δ e E x =
      Real.exp (P.S x/e) * P.product δ E plain x
/-- Complementary projection at u. -/
def proj (y : Vec n) := y - P.l P.u y • P.r P.u
/-- Weight for the small solution. -/
def weight (e χ x : ℝ) := Real.exp ((P.action e P.u + χ + (∫ t in P.u..x, P.ν t))/e)
/-- The mixed nonlinear boundary-value problem. Only the leading test at v is zero. -/
def Mixed (δ e χ : ℝ) (Z : EntryPath n d) : Prop :=
  let Y := P.incoming δ e
  P.Straight e P.u P.v Z.1 Z.2 ∧ Z.1 P.u = Y.w P.u ∧
  P.proj (Z.2 P.u) = P.proj (Y.y P.u) ∧ P.l P.v (Z.2 P.v) = 0 ∧
  ∀ x ∈ Icc P.u P.v, ‖Z.2 x‖ ≤ P.weight e χ x
/-- The reference trajectory, with existence and uniqueness required in MixedData. -/
def reference (δ e χ : ℝ) := Classical.epsilon (P.Mixed δ e χ)
/-- Exact signed subtraction at the terminal entrance, retaining endpoint v. -/
def amp (δ e χ : ℝ) :=
  Real.exp (-P.action e P.u/e) *
    P.l P.u ((P.incoming δ e).y P.u - (P.reference δ e χ).2 P.u)
/-- Uniqueness only on the domain of the BVP. The clock is irrelevant to this subtraction. -/
def MixedData (X : ℝ → ℝ) (δ e χ C c₀ : ℝ) :=
  let Z := P.reference δ e χ
  P.Mixed δ e χ Z ∧ (∀ W, P.Mixed δ e χ W → EqOn W.1 Z.1 (Icc P.u P.v) ∧ EqOn W.2 Z.2 (Icc P.u P.v)) ∧
  ‖Z.2 P.u‖ ≤ C * ‖P.proj ((P.incoming δ e).y P.u)‖ ∧
  ∀ x ∈ Icc P.u P.v, P.weight e χ x ≤ Real.exp (-c₀/e) ∧
    ‖Z.1 x - P.star X δ e‖ ≤ C * Real.exp (-c₀/e)
/-- The two estimates of (2.20), with the absolute errors kept separately. -/
def Match (X : ℝ → ℝ) (δ e χ E C ξ : ℝ) :=
  let k := P.K X δ e E P.u
  let err := C * (e * |k| + Real.exp (-ξ/e))
  ‖Real.exp (-P.action e P.u/e) • (P.incoming δ e).y P.u - k • P.r P.u‖ ≤ err ∧
    |P.amp δ e χ - k| ≤ err
end Passage

/-! ## The root, sign, first hit and clock in Theorem 2.5 -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- Logarithmic cost. Zero has infinite cost, even though Lean's real logarithm is total. -/
def cost (e A : ℝ) : WithTop ℝ := if A = 0 then ⊤ else ↑(-e * Real.log |A|)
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
/-- The signed nonlinear test, including unconditional entry and the zero case. -/
def Decision (δ e χ h₀ C : ℝ) : Prop :=
  let A := P.amp δ e χ
  let Y := P.incoming δ e
  P.Travels δ e P.u Y ∧ Enters Y.y P.a δ ∧ Inside Y.y δ P.a P.u ∧
  (cost e A ≤ ↑(P.action e h₀) →
    P.HitLaw δ e (fun x => A * P.carry δ x) (e^2) e C (fun _ => True)) ∧
  (A = 0 → P.Excludes δ e P.v)
/-- Condition and conclusion for a pointwise relative perturbation of the finite product. -/
def Perturbed (X : ℝ → ℝ) (δ e χ E dErr C tol : ℝ) :=
  ∀ F : Fin m → ℝ, (∀ j, |F j - P.factor X δ e j| ≤ dErr * |P.factor X δ e j|) →
    P.amp δ e χ ≠ 0 ∧ (∀ x ∈ Icc P.u P.v, sgn (P.product δ E F x) = sgn (P.amp δ e χ)) ∧
    P.HitLaw δ e (P.product δ E F) (e^2 + e*dErr) (e + dErr) C (fun p => |p - P.b| < tol)
end Passage

section
variable {q n d m : ℕ} (K : Set (Vec q)) (D : Vec q → Passage n d m)
/-- Product substitution on arbitrary varying subfamilies with uniform logarithmic convergence.
The identically zero error gives the exact product. Error constants can be folded into dErr. -/
def Replacement (X : ℝ → ℝ) (δ χ : ℝ) (E : Vec q → ℝ → ℝ) (eligible : Vec q → Prop) :=
  ∀ R : ℝ → Set (Vec q),
    (∀ tol > 0, Small fun e => ∀ i ∈ K ∩ R e, eligible i →
      let k := (D i).K X δ e (E i e) (D i).b
      k ≠ 0 ∧ |e * Real.log (|k|)| < tol) →
    ∀ dErr : ℝ → ℝ, Tendsto dErr (𝓝[>] 0) (𝓝 0) → (Small fun e => 0 ≤ dErr e) →
      ∃ C > 0, ∀ tol > 0, Small fun e => ∀ i ∈ K ∩ R e, eligible i →
        (D i).Perturbed X δ e χ (E i e) (dErr e) C tol
end

/-! ## Estimates underlying §2.5 -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- Entrance expansion, clock expansion, gapped transport and both end filters, Lemma 3.1. -/
def LinearData (X : ℝ → ℝ) (δ e C ξ : ℝ) : Prop :=
  let B := P.A X δ e
  Evolves B e P.a P.v ∧
  ‖P.star X δ e - P.w₀ - e • P.shift δ‖ ≤ C * e^2 ∧
  (∀ x ∈ Icc P.a P.v, ‖B x - P.A₀ x - e • P.A₁ δ x‖ ≤ C * e^2 ∧
    |P.k x (P.star X δ e) 0 e - P.k₀ x - e*P.k₁ δ x| ≤ C * e^2) ∧
  (OnPairs P.a P.v fun t x => Icc t x ⊆ P.regularSet →
    let V₀ := normEvol B P.lam e x t
    let T := P.regularMap δ x t
    ‖V₀ - T‖ ≤ C*(e + Real.exp (-ξ*(x-t)/e)) ∧ ‖V₀ (P.r t) - T (P.r t)‖ ≤ C*e) ∧
  (∀ j, let D := P.factor X δ e j
    ‖P.V X δ e (P.right j) (P.left j) - D • outer (P.r (P.right j)) (P.l (P.left j))‖ ≤
      C*(e * |D| + Real.exp (-ξ/e)))
/-- Short attracting interval for the initial projection. -/
def Short (X : ℝ → ℝ) (l : ℝ) :=
  0 < l ∧ P.a + l < P.u ∧ (∀ j, P.a + l < P.left j) ∧
  EqOn X id (Icc 0 l) ∧ ∀ x ∈ Icc P.a (P.a + l), P.lam x < 0
/-- Tracking, entrance time integral, and interior comparison from Lemmas 3.2, 3.4 and 3.5. -/
def Through (X : ℝ → ℝ) (δ e l C ξ : ℝ) : Prop :=
  let Y := P.incoming δ e
  let w := P.star X δ e
  let a₀ := P.a + l
  let v := fun x => Real.exp (-P.action e x/e) • Y.y x
  (∀ s ∈ Icc 0 (l/e), ‖Y.w (P.a+e*s) - w‖ ≤ C*e*Real.exp (-ξ*s)) ∧
  |(∫ t in P.a..a₀, P.k t (Y.w t) (Y.y t) e - P.k t w 0 e)/e - P.Jin δ| ≤ C*e ∧
  ∀ x ∈ Icc a₀ P.u,
    ‖v x - P.V X δ e x a₀ (v a₀)‖ + ‖Y.w x - w‖ + ‖Y.y x‖ ≤ C*Real.exp (-ξ/e)
/-- A weight with a strict margin, fixed independently of ε. -/
def Budget (χ c : ℝ) :=
  ∀ x ∈ Icc P.u P.v, P.S P.u + χ + (∫ t in P.u..x, P.ν t) < -c
/-- Equality on the mixed interval. -/
def SameReference (δ e χ χ' : ℝ) :=
  let Z := P.reference δ e χ
  let W := P.reference δ e χ'
  EqOn W.1 Z.1 (Icc P.u P.v) ∧ EqOn W.2 Z.2 (Icc P.u P.v)
end Passage

/-! ## Additional checks on the constructions in §2 -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- Dependence on the join section for each orientation, through the frozen hit. -/
def SmoothExit (δ : ℝ) :=
  ∀ σ : ℝ, |σ| = 1 →
    let Z := fun p => P.out δ p σ
    ContDiffOn ℝ ∞ (fun p => ((Z p).2, P.shiftOut δ p σ, P.Jout δ p σ)) (Icc P.u P.v) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (Z z.1).1 ((Z z.1).2 + z.2))
      (Icc P.u P.v ×ˢ Iic 0)
/-- Duhamel formula (2.10) for the chosen outgoing branch. -/
def FrozenIntegral (δ : ℝ) :=
  ∀ p ∈ Icc P.u P.v, ∀ σ : ℝ, |σ| = 1 → let Z := P.out δ p σ
    ∀ s ≤ Z.2,
      let h := fun t =>
        NormedSpace.exp ((s-t) • P.A₀ p) (P.F p P.w₀ (Z.1 t) 0 - P.A₀ p (Z.1 t))
      IntegrableOn h (Iic s) ∧
      Z.1 s = (σ*Real.exp (P.lam p*s)) • P.r p + ∫ t in Iic s, h t
/-- Exact composition of the two propagators in (2.12). -/
def Normalized (X : ℝ → ℝ) (δ e : ℝ) :=
  let B := P.A X δ e
  ∀ l ∈ ({P.lam, P.rate e} : Set (ℝ → ℝ)), let V := normEvol B l e
    IntervalIntegrable l volume P.a P.v ∧
    ∀ s ∈ Icc P.a P.v, V s s = 1 ∧ ∀ t ∈ Icc P.a P.v, ∀ x ∈ Icc P.a P.v,
      V x t * V t s = V x s
/-- A linear terminal fast equation in a fixed neighborhood of the reference state. -/
def LinearEnd (X : ℝ → ℝ) (δ ρ : ℝ) :=
  Small fun e => ∀ x ∈ Icc P.u P.v, ∀ w ∈ Metric.closedBall P.w₀ ρ,
    ∀ y ∈ Metric.closedBall (0 : Vec n) ρ, P.F x w y e = P.A X δ e x y
/-- Exact quotient (2.19), with its denominator estimate. The mixed subtraction defines
the left side before any linearity restriction. -/
def Quotient (X : ℝ → ℝ) (δ e χ C : ℝ) :=
  let L := (P.l P.v).comp (normEvol (P.A X δ e) P.lam e P.v P.u)
  let a := L (P.r P.u)
  a ≠ 0 ∧ |a - P.carry δ P.v| ≤ C*e ∧
    P.amp δ e χ = Real.exp (-P.action e P.u/e) * L ((P.incoming δ e).y P.u) / a
end Passage

section
variable {q n d m : ℕ} (K : Set (Vec q)) (D : Vec q → Passage n d m)
/-- Admissible weights in (2.16). -/
def Weight (χ : ℝ) := 0 < χ ∧ ∃ c > 0, ∀ i ∈ K, (D i).Budget χ c
/-- Results uniform at fixed radius, with no nonvanishing condition for the exact test. -/
def ReturnAt (h₀ : Vec q → ℝ) (X : ℝ → ℝ) (δ χ : ℝ) :=
  (∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, let P := D i
    P.LinearData X δ e C ξ ∧ P.Normalized X δ e ∧ P.ProductData X δ e ∧
    P.MixedData X δ e χ C ξ ∧ P.Decision δ e χ (h₀ i) C) ∧
  (∀ tol > 0, Small fun e => ∀ i ∈ K, let P := D i
    |P.amp δ e χ| ≤ Real.exp (tol/e) ∧
    OnPairs P.a P.v fun t x => ‖P.V X δ e x t‖ ≤ Real.exp (tol/e)) ∧
  (∀ χ', Weight K D χ' → Small fun e => ∀ i ∈ K, (D i).SameReference δ e χ χ') ∧
  (∀ ν' : Vec q → ℝ → ℝ, let D' := fun i => { D i with ν := ν' i }
    Passage.Family K D' → ∀ χ', Weight K D' χ' → Small fun e => ∀ i ∈ K,
      let Z := (D i).reference δ e χ
      let W := (D' i).reference δ e χ'
      EqOn W.1 Z.1 (Icc (D i).u (D i).v) ∧ EqOn W.2 Z.2 (Icc (D i).u (D i).v)) ∧
  (∀ i ∈ K, ∀ r > 0, (D i).LinearEnd X δ r →
    ∃ C > 0, Small fun e => (D i).Quotient X δ e χ C) ∧
  (∀ l, (∀ i ∈ K, (D i).Short X l) → ∃ C > 0, ∃ ξ > 0, Small fun e =>
    ∀ i ∈ K, (D i).Through X δ e l C ξ) ∧
  (∀ h₁ : Vec q → ℝ, ContinuousOn h₁ K → (∀ i ∈ K, (D i).u ≤ h₁ i ∧ h₁ i < h₀ i) →
    Small fun e => ∀ i ∈ K, let P := D i
      ↑(P.action e (h₀ i)) < Passage.cost e (P.amp δ e χ) → P.Excludes δ e (h₁ i)) ∧
  ∀ β > 0,
    (∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, let P := D i
      β ≤ |P.incident δ| → P.Match X δ e χ (P.incident δ) C ξ) ∧
    Replacement K D X δ χ (fun i _ => (D i).incident δ) (fun i => β ≤ |(D i).incident δ|)
/-- Theorem 2.5 including the validity of Constructions 2.2–2.4. -/
def ReturnSpec : Prop :=
  ∀ (n d m q : ℕ) (K : Set (Vec q)) (D : Vec q → Passage n d m), Passage.Family K D →
  ∀ h₀ : Vec q → ℝ, ContinuousOn h₀ K → (∀ i ∈ K, (D i).b < h₀ i ∧ h₀ i < (D i).v) →
    (Small fun χ => Weight K D χ) ∧
    (∀ β > 0, Small fun δ => ∀ i ∈ K, let P := D i
      β ≤ |P.l P.a P.θ| → P.incident δ ≠ 0) ∧
    ∃ ρ > 0, (∀ i ∈ K, (D i).Chart ρ) ∧
      ∀ X, Stop X ρ → (∃ l, ∀ i ∈ K, (D i).Short X l) ∧
        ∃ C₀ > 0, Small fun δ =>
          (∃ r > 0, ∀ i ∈ K, let P := D i
            P.FrozenData δ C₀ ∧ P.ExitData δ C₀ ∧ P.SmoothExit δ ∧
            P.FrozenIntegral δ ∧ P.EntryData X δ r) ∧
          (∀ X', Stop X' ρ → ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K,
            ‖(D i).star X δ e - (D i).star X' δ e‖ ≤ C*Real.exp (-ξ/e)) ∧
          ∀ χ, Weight K D χ → ReturnAt K D h₀ X δ χ
end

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

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The fixed-data case of the hypotheses, with vacuous parameter dependence. -/
def Fixed := Family ({0} : Set (Vec 0)) (fun _ => P)
end Passage

/-- Uniform polynomial bound on every subinterval, in the indicated normalization. -/
def Poly {n : ℕ} (V : ℝ → ℝ → ℝ → Op n) (a b : ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ C > 0, Small fun e =>
    OnPairs a b fun t x => ‖V e x t‖ ≤ C * e ^ (-M)
/-- Flatness at zero from the positive side, allowing constants depending on the order. -/
def Flat {E : Type} [Norm E] (f : ℝ → E) :=
  ∀ j : ℕ, f =O[𝓝[>] 0] (fun e : ℝ => e^j)

namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- Projection at a fixed early section, Lemma 3.4, including all orders in the flat case. -/
def Projected (X : ℝ → ℝ) (δ l : ℝ) :=
  let x := P.a + l
  let y := fun e => Real.exp (-P.S x/e) • (P.incoming δ e).y x
  (∀ j, (∃ β > 0, P.Order X δ j β) →
    (fun e => y e - P.incidentAt X δ j e • P.regularMap δ x P.a (P.r P.a)) =O[𝓝[>] 0]
      (fun e : ℝ => e^(j+1))) ∧ ((∀ j, P.E X δ j = 0) → Flat y)
/-- Near b the zero of the current action is unique, and there is an inclusive exclusion. -/
def FlatDelay (δ : ℝ) :=
  ∀ C > 0, ∀ tol > 0, Small fun e => ∃ b ∈ Ioo P.u P.v,
    P.action e b = 0 ∧ (∀ x ∈ Icc P.u P.v, P.action e x = 0 → x = b) ∧
    |b - P.b| < tol ∧ b + C*e*logScale e < P.v ∧ P.Excludes δ e (b + C*e*logScale e)
/-- Finite-order product substitution and the distinct polynomial-growth clause. -/
def WeakAt (X : ℝ → ℝ) (δ χ : ℝ) :=
  (∀ j, (∃ β > 0, P.Order X δ j β) →
    (∃ C > 0, ∃ ξ > 0, Small fun e => P.Match X δ e χ (P.incidentAt X δ j e) C ξ) ∧
    Replacement ({0} : Set (Vec 0)) (fun _ => P) X δ χ (fun _ => P.incidentAt X δ j) (fun _ => True)) ∧
  (Poly (P.V X δ) P.a P.v →
    ((∀ j, P.E X δ j = 0) ∨ (∃ i, Flat fun e => P.factor X δ e i)) →
      Flat (fun e => P.amp δ e χ) ∧ P.FlatDelay δ)
end Passage

/-- Lemma 3.4 and Corollary 3.7. The two possible flatness hypotheses are alternatives. -/
def WeakSpec : Prop :=
  ∀ (n d m : ℕ) (P : Passage n d m), P.Fixed →
    (Small fun χ => ∃ c > 0, P.Budget χ c) ∧
    ∃ ρ > 0, P.Chart ρ ∧ ∀ X, Stop X ρ → (∃ l, P.Short X l) ∧
      ∃ C₀ > 0, Small fun δ =>
        P.FrozenData δ C₀ ∧ (∃ r > 0, P.EntryData X δ r) ∧ P.JetData X δ ∧
        (∀ X', Stop X' ρ → P.E X δ = P.E X' δ) ∧
        (∃ C > 0, ∃ ξ > 0, Small fun e => let Y := P.incoming δ e
          P.Travels δ e P.u Y ∧ Enters Y.y P.a δ ∧ Inside Y.y δ P.a P.u ∧
          P.LinearData X δ e C ξ ∧ P.Normalized X δ e ∧ P.ProductData X δ e) ∧
        (∀ l, P.Short X l → P.Projected X δ l ∧
          ∃ C > 0, ∃ ξ > 0, Small fun e => P.Through X δ e l C ξ) ∧
        ∀ χ > 0, (∃ c > 0, P.Budget χ c) →
          (∃ C > 0, ∃ ξ > 0, Small fun e => P.MixedData X δ e χ C ξ) ∧
          P.WeakAt X δ χ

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

/-! ## Exact two-oscillator equation (5.2) -/

/-- Complex-valued coefficient functions in the variable s. -/
structure Oscillator where
  B : ℂ → ℂ
  C : ℂ → ℂ

namespace Oscillator
open Complex
variable (D : Oscillator)
/-- Closed frequency range. -/
def band : Set ℝ := Icc 0 (5/2)
/-- Bounded real-interval slices. Values off the interval need not be regular in Lemma 5.3. -/
def Slice (M : ℝ) :=
  ContinuousOn (fun t : ℝ => D.B t) (Icc (-2) 5) ∧
  ContinuousOn (fun t : ℝ => D.C t) (Icc (-2) 5) ∧
  ∀ t ∈ Icc (-2 : ℝ) 5, ‖D.B t‖ ≤ M ∧ ‖D.C t‖ ≤ M
/-- Original system in x, with the full complex phase. -/
def field (e ν : ℝ) : Planes.Field := fun x y =>
  pair ((-1 + I*(1+ν)) * y 0 + e * D.B (x+1) * y 1)
       (e * D.C (x+1) * y 0 + (x+I) * y 1)
/-- Solution from −3. -/
def Y (e ν : ℝ) := Planes.flow (D.field e ν) e (-3) (pair 1 0)
/-- Shifted variable evaluated at x. -/
def z (ν x : ℝ) := x + 1 - I*ν
/-- Quadratic saddle phase. -/
def phase (w : ℂ) := w^2/2
/-- The shifted components (U,V) before the second normalization. -/
def shifted (e ν x : ℝ) :=
  exp (-(-1 + I*(1+ν))*(x+3)/e) • D.Y e ν x
/-- Shifted equation (5.3), evaluated on the original real path with dz/dx = 1. -/
def ShiftedODE (e ν : ℝ) :=
  let W := D.shifted e ν
  W (-3) = pair 1 0 ∧ ∀ x ∈ Icc (-3 : ℝ) 4,
    HasDerivWithinAt W
      (pair (D.B (x+1) * W x 1) (z ν x/e * W x 1 + D.C (x+1) * W x 0)) (Icc (-3) 4) x
/-- Components after removing the two exponentials in §5.3. -/
def scaled (e ν x : ℝ) :=
  exp (-phase (z ν x)/e) • D.shifted e ν x
/-- Elapsed time for constant physical speed ε. -/
def time (e x : ℝ) := ∫ _ in (-3 : ℝ)..x, 1/e
/-- First radius hit, allowing the observation section itself. -/
def Hit (e ν x : ℝ) := x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x
/-- Outward derivative, including the left derivative for a hit at 4. -/
def Transverse (e ν x : ℝ) :=
  0 < derivWithin (fun t => ‖D.Y e ν t‖) (Icc (-3) 4) x
/-- Mixed conditions at 2 and 4 for the actual input. -/
def Mixed (e ν : ℝ) (Y : ℝ → Planes) :=
  Planes.ODE (D.field e ν) e 2 4 Y ∧ Y 2 0 = D.Y e ν 2 0 ∧ Y 4 1 = 0
/-- Existence, mixed subtraction, exact decision, and logarithmic formula (5.7). -/
def Test (e ν C ξ : ℝ) :=
  let y := D.Y e ν
  let V := D.scaled e ν 4 1
  Planes.Actual (D.field e ν) e (-3) 4 ∧ D.ShiftedODE e ν ∧
  Enters y (-3) 1 ∧ Inside y 1 (-3) 2 ∧
  (∃ Z, D.Mixed e ν Z ∧ (∀ W, D.Mixed e ν W → EqOn W Z (Icc 2 4)) ∧
    ∀ x ∈ Icc (2 : ℝ) 4, ‖Z x‖ ≤ C*Real.exp (-ξ/e) ∧
      y x - Z x = Planes.flow (D.field e ν) e 2 (pair 0 (y 2 1 - Z 2 1)) x) ∧
  ((∃ x, D.Hit e ν x) ↔ 1 ≤ ‖y 4‖) ∧ (Inside y 1 (-3) 4 ↔ ‖y 4‖ < 1) ∧
  ∀ x, D.Hit e ν x → 2 < x ∧ D.Transverse e ν x ∧ V ≠ 0 ∧
    |x^2 - (5 + ν^2 - 2*e*Real.log ‖V‖)| ≤ C*e^2 ∧ time e x = (x+3)/e
/-- Lemma 5.3 with the weaker bounded continuous hypotheses. -/
def TestSpec : Prop :=
  ∀ M > 0, ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ D : Oscillator, D.Slice M →
    ∀ ν ∈ band, D.Test e ν C ξ
end Oscillator

namespace Oscillator
open Complex
variable (D : Oscillator)
/-- The paths from Appendix D.1 in the z coordinate, translated back to the s domain.
The segment from 16 to z₀² is lifted on the negative-real-part branch. -/
def Arcs (U : Set ℂ) : Prop :=
  (∀ x ∈ Icc (-2 : ℝ) 5, (x : ℂ) ∈ U) ∧ ∀ ν ∈ band,
    let onPath := fun w => w + I*ν ∈ U
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w.re < 0 → w^2 = 16*(1-t) + t*(z ν (-3))^2 → onPath w) ∧
    (∀ s ∈ Icc (3 : ℝ) 5, let z₁ := Real.sqrt (s^2-ν^2)
      (∀ t ∈ Icc (-4 : ℝ) z₁, onPath t) ∧
      ∀ t ∈ Icc (0 : ℝ) ν, onPath (Real.sqrt (z₁^2+t^2) - I*t)) ∧
    (2 ≤ ν → ∀ t ∈ Icc (-2 : ℝ) 2, onPath (t - I*Real.sqrt (t^2+ν^2-4))) ∧
    (ν < 2 → ∀ t ∈ Icc (0 : ℝ) ν, onPath (-Real.sqrt (4-ν^2+t^2) - I*t))
/-- Common holomorphic domain and uniform nonzero endpoint and saddle samples. -/
def Analytic :=
  D.C (-2) ≠ 0 ∧ (∀ ν ∈ band, D.C (I*ν) ≠ 0) ∧
    ∃ U, IsOpen U ∧ IsSimplyConnected U ∧ Arcs U ∧ DifferentiableOn ℂ D.B U ∧ DifferentiableOn ℂ D.C U
/-- Saddle contribution. -/
def P₁ (e ν : ℝ) := Real.sqrt (2*Real.pi*e) * D.C (I*ν)
/-- Finite entrance contribution, retaining its oscillatory phase. -/
def P₂ (e ν : ℝ) := e * D.C (-2) / z ν (-3) * exp (-phase (z ν (-3))/e)
/-- Complex interference. -/
def P (e ν : ℝ) := D.P₁ e ν + D.P₂ e ν
/-- Absolute scale before cancellation. -/
def N₀ (e ν : ℝ) := ‖D.P₁ e ν‖ + ‖D.P₂ e ν‖
/-- Cancellation ratio. -/
def ratio (e ν : ℝ) := ‖D.P e ν‖ / D.N₀ e ν
/-- Equation (5.5) uses N₀ even when the two contributions cancel. -/
def TwoTerms (e ν C : ℝ) :=
  0 < D.N₀ e ν ∧ ∀ x ∈ Icc (2 : ℝ) 4,
    ‖D.scaled e ν x 0‖ ≤ C * e * D.N₀ e ν ∧
    ‖D.scaled e ν x 1 - D.P e ν‖ ≤ C * e * logScale e * D.N₀ e ν
/-- The uniform vanishing error condition, on an arbitrary frequency subfamily. -/
def Resolved (R : ℝ → Set ℝ) :=
  ∀ tol > 0, Small fun e => ∀ ν ∈ band ∩ R e,
    0 < D.ratio e ν ∧ e*logScale e / D.ratio e ν < tol
/-- The observed return and its physical time in (5.6). -/
def Selection (e ν C : ℝ) :=
  let R := 5 + ν^2 - 2*e*Real.log ‖D.P e ν‖
  D.P e ν ≠ 0 ∧ 0 < R ∧ ∃ x ∈ Ioo (2 : ℝ) 4, D.Hit e ν x ∧ D.Transverse e ν x ∧
    |x - Real.sqrt R| ≤ C*e^2*logScale e / D.ratio e ν ∧ time e x = (x+3)/e
/-- Theorem 5.2, with separate quantifiers for the uniform selection and fixed detuning. -/
def FrequencySpec : Prop :=
  ∀ D : Oscillator, D.Analytic →
    (∃ C > 0, ∃ ξ > 0, Small fun e => ∀ ν ∈ band, D.Test e ν C ξ ∧ D.TwoTerms e ν C) ∧
    (∃ C > 0, ∀ R, D.Resolved R → Small fun e => ∀ ν ∈ band ∩ R e, D.Selection e ν C) ∧
    ∀ ν ∈ band, D.Resolved (fun _ => {ν}) ∧ ∀ tol > 0, Small fun e =>
      ∃ x, D.Hit e ν x ∧ |x - min (Real.sqrt (5+ν^2)) 3| < tol
end Oscillator

/-! ## Cancellation in two real parameters, §5.4 -/
namespace Oscillator
open Complex
variable (D : Oscillator)
/-- The value of the saddle coefficient at limiting detuning. -/
def aStar := Real.sqrt (2*Real.pi) * D.C (2*I)
/-- Limiting endpoint coefficient. -/
def bStar := D.C (-2) / (-2-2*I)
/-- The complex plane here represents the two real parameters (r,φ). -/
def Center (w : ℂ) := D.aStar + D.bStar * exp (w.re - I*w.im) = 0
/-- The half-open angular convention around the chosen limiting zero. -/
def Strip (w x : ℂ) := x.im ∈ Ico (w.im - Real.pi) (w.im + Real.pi)
/-- Relations (5.9), before reducing the phase to the strip. -/
def Coord (j : ℤ) (x : ℂ) (e ν : ℝ) :=
  let p := 1/e
  0 < e ∧ ν ∈ band ∧ x.re = ((ν^2-4)*p - Real.log p)/2 ∧
    2*ν*p = 2*Real.pi*j + x.im
/-- Actual inverse of the coordinate relations. Used only on a neighborhood with unique inverse. -/
def parameters (j : ℤ) (x : ℂ) :=
  Classical.epsilon fun t : ℝ × ℝ => Coord j x t.1 t.2
/-- Second output v(4) itself, in parameter coordinates. -/
def terminal (j : ℤ) (x : ℂ) :=
  let t := parameters j x
  D.Y t.1 t.2 4 1
/-- Equation (5.10), evaluated for the uniquely reconstructed parameters. -/
def rescaled (j : ℤ) (x : ℂ) :=
  let t := parameters j x
  Real.sqrt (1/t.1) • D.scaled t.1 t.2 4
/-- The exponential radius (5.11), evaluated at the actual zero. -/
def radius (j : ℤ) (c : ℂ) :=
  let p := 1/(parameters j c).1
  p / ‖D.aStar‖ * Real.exp (c.re - 7*p/2)
/-- A genuine local chart around the specified center. -/
def Chart (w : ℂ) (j : ℤ) (c : ℂ) (e₀ : ℝ) :=
  ∀ᶠ x in 𝓝 c, Strip w x ∧
    let t := parameters j x
    Coord j x t.1 t.2 ∧ t.1 < e₀ ∧
      ∀ e ν, Coord j x e ν → t = (e,ν)
/-- Real simple zero, unique across the whole small-ε strip at this index. -/
def Simple (w : ℂ) (j : ℤ) (c : ℂ) (e₀ : ℝ) :=
  Chart w j c e₀ ∧ D.terminal j c = 0 ∧
  DifferentiableAt ℝ (D.terminal j) c ∧ Function.Bijective (fderiv ℝ (D.terminal j) c) ∧
  ∀ x, Strip w x → ∀ e ν, Coord j x e ν → e < e₀ →
    (D.Y e ν 4 1 = 0 ↔ x = c)
/-- Smooth polar graph, the exact interior and the unique unit-norm point on each ray. -/
def Boundary (w : ℂ) (j : ℤ) (c : ℂ) (e₀ err : ℝ) (ρ : ℂ → ℝ) :=
  0 < D.radius j c ∧ SmoothNear ρ {u | ‖u‖ = 1} ∧
  ∀ u : ℂ, ‖u‖ = 1 → 0 < ρ u ∧ |ρ u / D.radius j c - 1| ≤ err ∧
    (∀ s ∈ Icc (0 : ℝ) (ρ u), Chart w j (c + s • u) e₀) ∧
    ∀ s ≥ 0, let x := c + s • u
      Strip w x → ∀ e ν, Coord j x e ν → e < e₀ →
        (Inside (D.Y e ν) 1 (-3) 4 ↔ s < ρ u) ∧
        (‖D.Y e ν 4‖ = 1 ↔ s = ρ u) ∧ (s = ρ u → D.Hit e ν 4)
end Oscillator

namespace Oscillator
variable (D : Oscillator)
/-- Sequential set of limiting return sections with ν²−4 = ε log(1/ε) + O(ε). -/
def Limits : Set ℝ :=
  {b | ∃ e ν x : ℕ → ℝ, NullSeq e ∧ Tendsto x atTop (𝓝 b) ∧
    (∀ᶠ i in atTop, ν i ∈ band ∧ D.Hit (e i) (ν i) (x i)) ∧
    (fun i => ν i ^ 2 - 4 - e i * logScale (e i)) =O[atTop] e}
/-- Uniform derivatives and exact terminal norm in (D.2)–(D.3) on each fixed bounded set. -/
def ParameterLaw :=
  ∀ L > 0, ∀ m : ℕ, ∃ C > 0, ∀ᶠ j : ℤ in atTop,
    let H := fun x => D.rescaled j x 0
    let F := fun x : ℂ => D.rescaled j x 1 - D.aStar -
      D.bStar * Complex.exp (x.re - Complex.I*x.im)
    1 < j ∧ SmoothNear (parameters j) (Metric.closedBall (0:ℂ) L) ∧
    SmoothNear (D.rescaled j) (Metric.closedBall (0:ℂ) L) ∧
    ∀ x ∈ Metric.closedBall (0:ℂ) L, let t := parameters j x
      let p := 1/t.1
      Coord j x t.1 t.2 ∧ (∀ e ν, Coord j x e ν → t = (e,ν)) ∧
      ‖D.Y t.1 t.2 4‖ = Real.exp (7*p/2-x.re)/p * ‖D.rescaled j x‖ ∧
      ∀ i ≤ m, ‖iteratedFDeriv ℝ i H x‖ ≤ C/j ∧
        ‖iteratedFDeriv ℝ i F x‖ ≤ C*Real.log j/j
/-- Corollary 5.4. All small-ε zeros and nonreturn points are accounted for. -/
def ZeroSpec : Prop :=
  ∀ D : Oscillator, D.Analytic →
    D.ParameterLaw ∧ D.Limits = Icc 3 4 ∧ (∃ w, D.Center w) ∧ ∀ w, D.Center w →
    ∃ J : ℤ, 1 < J ∧ ∃ e₀ > 0, ∃ C > 0, ∃ c : ℤ → ℂ, ∃ ρ : ℤ → ℂ → ℝ,
      (∀ j ≥ J, let err := C * Real.log j / j
        dist (c j) w ≤ err ∧ D.Simple w j (c j) e₀ ∧ D.Boundary w j (c j) e₀ err (ρ j)) ∧
      Tendsto (fun j => (parameters j (c j)).1) atTop (𝓝[>] 0) ∧
      (Small fun e => e < e₀ ∧ ∀ ν ∈ band,
        (∃ j x, Strip w x ∧ Coord j x e ν) ∧
        ∀ j x, Strip w x → Coord j x e ν →
          (D.Y e ν 4 1 = 0 ↔ J ≤ j ∧ x = c j) ∧
          (Inside (D.Y e ν) 1 (-3) 4 ↔ J ≤ j ∧
            ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ s ∈ Ico (0 : ℝ) (ρ j u), x = c j + s • u))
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
/-- Unaugmented rate, used in §7. -/
def rate (J : ℕ) (S : Scale q) (x : ℝ) := absc (G.star J S.ξ S.e x)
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

namespace Passage
variable {n d k : ℕ} (P : Passage n d 1)
/-- The exact displaced linearization on the single interior cut, at fixed data. -/
def Aligned (X : ℝ → ℝ) (δ : ℝ) (G : Graded n k 0) :=
  ∃ r > 0, ∀ e ∈ Icc 0 r, EqOn (G.A 0 e) (P.A X δ e) (Icc (P.left onlyCut) (P.right onlyCut))
/-- The unaugmented normalization throughout §§7.1–7.3. -/
def signedRate (G : Graded n k 0) (m : ℕ) : Passage n d 1 :=
  { P with rate := fun e x => if x ∈ Icc (P.left onlyCut) (P.right onlyCut)
      then G.rate (chainOrder k m) (chainScale k m e) x else P.lam x }
end Passage

/-- A strictly decreasing sequence of positive ε approaching zero. -/
def Decreasing (e : ℕ → ℝ) := StrictAnti e ∧ (∀ i, 0 < e i) ∧ NullSeq e

namespace Passage
variable {n d : ℕ} (P : Passage n d 1)
/-- Exact mixed cancellations for one sequence, plus a separate sequence for every target. -/
def Resonance (X : ℝ → ℝ) (δ χ : ℝ) :=
  (∃ e, Decreasing e ∧ ∃ C > 0, ∃ ξ > 0, ∀ i,
    P.Travels δ (e i) P.u (P.incoming δ (e i)) ∧ P.MixedData X δ (e i) χ C ξ ∧
    P.amp δ (e i) χ = 0 ∧ P.Excludes δ (e i) P.v) ∧
  ∀ b' ∈ Ico P.b P.v, ∃ e x : ℕ → ℝ, Decreasing e ∧ Tendsto x atTop (𝓝 b') ∧
    ∀ i, x i ∈ Ioc P.u P.v ∧ ∃ Y, P.Hits δ (e i) (x i) Y ∧ Outward Y.y (x i)
end Passage

/-- Corollary 7.5. The system, cut, incident order, sign and observation endpoint are fixed. -/
def ResonanceSpec : Prop :=
  ∀ n d k m : ℕ, ∀ P : Passage n d 1, P.Fixed →
    ∃ ρ > 0, P.Chart ρ ∧ ∀ X, Stop X ρ → Small fun δ =>
      (∃ r > 0, P.EntryData X δ r) ∧ P.JetData X δ ∧
      ∀ G : Graded n k 0, P.Aligned X δ G → G.Chain m (P.left onlyCut) (P.right onlyCut) →
      G.corner m < 0 → (∃ j, ∃ β > 0, P.Order X δ j β) →
        ∀ χ > 0, (∃ c > 0, P.Budget χ c) → (P.signedRate G m).Resonance X δ χ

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

namespace PairCuts
variable {g : ℕ} (W : PairCuts g)
/-- Frame-invariant discriminant of the leading pair, computed pointwise without choosing
a smooth frame. Pointwise separation is checked in Isolated. -/
def discriminant (A : Op g) :=
  let T := Classical.epsilon (SplitPair A)
  let M := mat (groupBlock 2 (T.inverse * A * T))
  M.trace^2 - 4*M.det
/-- Real pair separated from the other rates at every point, and two independent row
restrictions. Only a pointwise real basis of the two invariant summands is needed here. -/
def Isolated (F : ℝ → Op g) :=
  SmoothNear W.p (Icc W.a W.b) ∧
  Turns (fun t => discriminant (F t)) W.a W.l W.r W.b ∧
  ∀ t ∈ Icc W.a W.b, ∃ T, SplitPair (F t) T ∧
    let Y := T.comp (insertAt g 2 0)
    let R := rows ((W.p t).comp Y) (((W.p t).comp (F t)).comp Y)
    InversePair R R.inverse
/-- The spectral hypotheses of Corollary 7.6 before choosing the limiting frames. -/
def Prescribed (F : ℝ → Op g) (xs : List (PairCuts g)) :=
  xs.Pairwise (fun W Z => W.b < Z.a) ∧ (∀ W ∈ xs, W.Isolated F) ∧
    ∀ t, (∀ W ∈ xs, t ∉ Icc W.l W.r) → Leader (F t) (absc (F t)) 0
/-- Smooth frames exist on exactly these extensions, with these rows and these turns. -/
def Lift (F : ℝ → Op g) :=
  ∀ xs, Prescribed F xs →
    ∃ ws : List (Window g), ws.map Window.toPairCuts = xs ∧ Window.Arrangement F ws
end PairCuts

/-! ## Several separated pairs and the normalization change -/
namespace Graded
variable {n g : ℕ} (G : Graded n g 0)
/-- Constant part of the limiting pencil in §7.4. -/
def pencilPart (k : ℕ) :=
  let E := Reduction.term g (G.A 0) (G.R 0) (gradeOrder k) 1 G.c
  G.upper 0 G.c + op fun i j =>
    if G.level i = k-1 ∧ G.level j = 0 then mat E i j else 0
/-- Limiting pencil F of Corollary 7.6. -/
def pencil (k : ℕ) (t : ℝ) := t • G.D₀ G.c + G.pencilPart k
/-- Limiting correction per unit α². -/
def windowDensity (k : ℕ) (t : ℝ) := absc (G.pencil k t) - G.envelope t
/-- Both rates, both tested entries and both extended losses change together.
The constants outside and factor stand for the unchanged action and product off the cut. -/
def Renormalize (k : ℕ) (R₀ C₀ u v tol : ℝ) (S : Scale 0) :=
  let rate := G.rate (gradeOrder k) S
  let plus := G.plusRate k R₀ C₀ S
  let f := bump g R₀ C₀ S.η
  let I := ∫ t in S.t G.c u..S.t G.c v, f t
  let D := G.test 0 u v (G.V S rate v u)
  let E := G.test 0 u v (G.Vplus k R₀ C₀ S v u)
  let p := ∫ x in u..v, plus x
  let z := ∫ x in u..v, rate x
  let pow := S.α^(k-1)
  I = 2*R₀*C₀*(S.η*logScale S.η)^(1/((g:ℝ)+1)) ∧ 0 < I ∧ I < tol ∧ S.η < tol*I ∧
  (∀ x ∈ Icc u v, plus x - rate x = S.α * f (S.t G.c x)) ∧
  p - z = S.α^2 * I ∧ E = Real.exp (-I/S.η)*D ∧
  loss S.η (E/pow) = loss S.η (D/pow) + ↑I ∧
  (D = 0 → loss S.η (E/pow) = ⊤ ∧ loss S.η (D/pow) = ⊤) ∧
  ∀ outside factor : ℝ,
    Real.exp ((outside+p)/S.e) * (factor*E) = Real.exp ((outside+z)/S.e) * (factor*D)
/-- The two integrated estimates and the full multi-window product in (7.14). -/
def Windows (k : ℕ) (a b h : ℝ) (ws : List (Window g)) :=
  Integrable (G.windowDensity k) ∧
  ∃ b₁ > 0, ∃ b₂ > b₁, ∃ C > 0, ∀ tol > 0, Small fun e =>
    let S := chainScale k 1 e
    ∀ u v, G.Ends a b h u v →
      Growth (G.rate (gradeOrder k) S) (G.lam 0) u v S.α (∫ t, G.windowDensity k t) C tol ∧
      G.WindowMap k (gradeOrder k) S ws False u v (pairBound k (1/(k:ℝ))) b₁ b₂ C
end Graded

/-- Corollary 7.6 and (7.15). Precision on the augmented side includes the capped estimate. -/
def WindowsSpec : Prop :=
  ∀ n g k : ℕ, 3 ≤ k → ∀ G : Graded n g 0, ∀ a b, G.Short k a b →
    PairCuts.Lift (G.pencil k) ∧
  ∀ ws, Window.Arrangement (G.pencil k) ws → ∀ h > 0,
    G.Windows k a b h ws ∧
    (∀ R₀ > 0, ∀ C₀ > 0, ∀ tol > 0, Small fun e =>
      ∀ u v, G.Ends a b h u v → G.Renormalize k R₀ C₀ u v tol (chainScale k 1 e)) ∧
    ∃ L ≥ 1, (Small fun e => G.ScaleOK k (1/(k:ℝ)) L (chainScale k 1 e)) ∧
      ∀ᶠ R₀ in atTop, ∀ᶠ C₀ in atTop, ∀ K > 0,
        ∃ R CK, G.Precision k a b h (1/(k:ℝ)) L R₀ C₀ K R CK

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
/-- Relative change from the height giving a hit at the observation endpoint. -/
def excess (T e d : ℝ) := d/S.target e T - 1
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

/-! ## Locally invariant graphs and the projected scalar field -/

/-- Dependence on ε, x and the projected coordinate m, in that order. -/
abbrev Surface (E : Type) := ℝ → ℝ → ℝ → E

namespace Surface
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- First expansion coefficient, with its existence checked in Expansion. -/
def first (F : Surface E) (x m : ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) fun e => e⁻¹ • (F e x m - F 0 x m)
/-- Uniform expansion in the joint (x,m) derivatives through order j, including m = 0. -/
def Expansion (F : Surface E) (j : ℕ) (a b r ρ C : ℝ) :=
  let Y := fun e (z : ℝ × ℝ) => F e z.1 z.2
  let L := fun z : ℝ × ℝ => first F z.1 z.2
  ∀ z ∈ Icc a b ×ˢ Icc (-r) r,
    Tendsto (fun e => e⁻¹ • (Y e z - Y 0 z)) (𝓝[>] 0) (𝓝 (L z)) ∧
    ContDiffAt ℝ j L z ∧ ∀ e ∈ Icc 0 ρ, ContDiffAt ℝ j (Y e) z ∧ ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (fun w => Y e w - Y 0 w - e • L w) z‖ ≤ C*e^2
end Surface

/-- Only the graph itself is chosen. The functions in (9.13) are derived from it. -/
structure Graph (s : ℕ) where
  Y : Surface (Vec s)

namespace Graph
variable {s : ℕ} (G : Graph s) (S : Shot s)
/-- Actual oriented dual for ε > 0 with its prescribed limit at zero. -/
def dual (e x : ℝ) := if e = 0 then S.D.l₀ x else S.D.P.dual e x
/-- Linear rate, including the limiting branch at zero. -/
def rate (e x : ℝ) := if e = 0 then S.D.P.lam x else S.D.P.linearRate e x
/-- Projected nonlinear coefficient with continuous value at m = 0. -/
def coeff (e x m : ℝ) :=
  if m = 0 then dual S e x (S.D.homogeneous x (deriv (G.Y e x) 0) e)
  else dual S e x (S.D.N x (G.Y e x m) e) / m^(S.D.p+1)
/-- Projected graph dynamics. -/
def f (e x m : ℝ) := m * (rate S e x + m^S.D.p * G.coeff S e x m)
/-- Field for the renormalized variation. -/
def h (e x m : ℝ) := m^(S.D.p+1) * deriv (G.coeff S e x) m
/-- Local invariance expressed by the original vector equation, also at ε = 0. -/
def Invariant (e x m : ℝ) :=
  G.Y e x 0 = 0 ∧ dual S e x (G.Y e x m) = m ∧
  e • deriv (fun t => G.Y e t m) x + G.f S e x m • deriv (G.Y e x) m =
    S.D.field x (G.Y e x m) e
/-- Fixed-rectangle version of the expansions in Lemma 9.3. -/
def Valid (r ρ C : ℝ) :=
  let a := S.left
  let b := S.D.X S.T₁
  Surface.Expansion G.Y 2 a b r ρ C ∧ Surface.Expansion (G.coeff S) 3 a b r ρ C ∧
  Surface.Expansion (G.f S) 2 a b r ρ C ∧ Surface.Expansion (G.h S) 2 a b r ρ C ∧
  G.coeff S 0 S.D.P.b 0 = S.D.c ∧
  ∀ x ∈ Icc a b, ∀ m ∈ Icc (-r) r,
    ‖G.Y 0 x m - m • S.D.r₀ x‖ ≤ C * |m|^(S.D.p+1) ∧
    ∀ e ∈ Icc 0 ρ, G.Invariant S e x m
end Graph

namespace Graph
variable {s : ℕ} (G : Graph s) (S : Shot s)
/-- The variation after cancellation of the linear and leading nonlinear rates. -/
def quotientJ (e d x : ℝ) :=
  S.j e d x * S.M e d x ^ S.D.p / S.m e d x ^ (S.D.p+1)
/-- Four tracking estimates (9.14) throughout the pre-hit portion. -/
def Tracks (e d r C ξ : ℝ) :=
  ∀ t, S.StopAt e d t → ∀ x ∈ Icc S.left (S.D.X t),
    let m := S.m e d x
    let j := S.j e d x
    let decay := Real.exp (-ξ*(x-S.left)/e)
    m ∈ Ioo (0 : ℝ) r ∧ 0 < j ∧ 0 < quotientJ S e d x ∧
    ‖S.y e d x - G.Y e x m‖ ≤ C*m*decay ∧
    ‖S.variation e d x - j • deriv (G.Y e x) m‖ ≤ C*j*decay ∧
    |e * deriv (S.m e d) x - G.f S e x m| ≤ C*m*Real.exp (-ξ/e) ∧
    |e * deriv (fun z => Real.log (quotientJ S e d z)) x - G.h S e x m| ≤ C*Real.exp (-ξ/e)
/-- One invariant graph for every small ε and every permitted height, chosen before the allowance. -/
def Local (r : ℝ) :=
  0 < r ∧ (∃ ρ > 0, ∃ C > 0, G.Valid S r ρ C) ∧
  ∀ ω₀, Allowance ω₀ → ∃ C > 0, ∃ ξ > 0, Small fun e => S.Ray e C ∧
    ∀ d, Wide ω₀ e d → S.Cone e d C ξ ∧ G.Tracks S e d r C ξ
end Graph

/-- Lemma 9.3, with the initial estimates of Corollary 9.6 when starting at u. -/
def GraphSpec : Prop :=
  ∀ s : ℕ, ∀ D : Feedback s, ∀ fromU, D.Admissible fromU →
    Shot.Outer D fromU fun S => ∃ G : Graph s, ∃ r, G.Local S r

/-! ## Frozen outgoing state and the unstable positive branch -/
namespace Graph
variable {s : ℕ} (G : Graph s) (S : Shot s)
/-- First positive coordinate on the graph with the prescribed radius. -/
def Reaches (x m : ℝ) :=
  0 < m ∧ ‖G.Y 0 x m‖ = S.δ ∧ ∀ a ∈ Ico (0 : ℝ) m, ‖G.Y 0 x a‖ < S.δ
/-- m_δ(x) from the frozen graph. -/
def level (x : ℝ) := Classical.epsilon (G.Reaches S x)
/-- The hitting coordinate also exists to the left of b and for odd contact. -/
def Levels (r T : ℝ) :=
  let I := Icc (S.D.X (-T)) (S.D.X T)
  ContDiffOn ℝ 2 (G.level S) I ∧ ∀ x ∈ I, let d := G.level S x
    G.Reaches S x d ∧ d < r ∧ 0 < deriv (fun m => ‖G.Y 0 x m‖) d ∧
    (∀ m ∈ Ioc (0 : ℝ) r, ‖G.Y 0 x m‖ = S.δ → m = d)
/-- Equation selecting the small nonzero equilibrium on the oriented side. -/
def Root (x m : ℝ) :=
  let f := fun a => S.D.P.lam x + a^S.D.p * G.coeff S 0 x a
  0 < m ∧ f m = 0 ∧ ∀ a ∈ Ioo (0 : ℝ) m, f a < 0
/-- m_* extended by zero on the incoming side. -/
def branch (x : ℝ) := if S.D.P.b < x then Classical.epsilon (G.Root S x) else 0
/-- y_* in the original coordinates. -/
def equilibrium (x : ℝ) := G.Y 0 x (G.branch S x)
/-- Tangent eigenvalue Λ_*, extended by zero on the incoming side. -/
def unstable (x : ℝ) :=
  if S.D.P.b < x then deriv (G.f S 0 x) (G.branch S x) else 0
/-- The action uses Λ_* on the nonzero equilibrium branch. -/
def I (t : ℝ) := ∫ x in S.D.P.b..S.D.X t, G.unstable S x
/-- The true frozen vector equation, positive eigenvalue and contracting complement. -/
def Equilibrium (r x : ℝ) :=
  let m := G.branch S x
  let y := G.equilibrium S x
  let L := G.unstable S x
  let A := fderiv ℝ (fun z => S.D.field x z 0) y
  let tangent := deriv (G.Y 0 x) m
  G.Root S x m ∧ m < r ∧ m ≤ S.δ/8 ∧ m < G.level S x ∧
  S.D.field x y 0 = 0 ∧ S.D.l₀ x y = m ∧
  (∀ a ∈ Ioc (0 : ℝ) r, G.f S 0 x a = 0 → a = m) ∧
  0 < L ∧ tangent ≠ 0 ∧ A tangent = L • tangent ∧ Leader A L L ∧
  L = -(S.D.p : ℝ)*S.D.P.lam x + G.h S 0 x m
/-- Small-branch equivalents, action expansion, and local uniqueness in physical space. -/
def Branch (r T : ℝ) :=
  let b := S.D.P.b
  let v := S.D.X T
  let m := G.branch S
  let L := G.unstable S
  let a := G.I S
  let p := (S.D.p : ℝ)
  let θ := S.power
  ContinuousOn m (Icc b v) ∧ ContinuousOn L (Icc b v) ∧
  Tendsto (fun x => m x / (|S.D.P.lam x| / S.D.c)^(1/p)) (𝓝[>] b) (𝓝 1) ∧
  Tendsto (fun x => L x / (p * |S.D.P.lam x|)) (𝓝[>] b) (𝓝 1) ∧
  a 0 = 0 ∧ StrictMonoOn a (Icc 0 T) ∧ ContinuousOn a (Icc 0 T) ∧
  ∃ C > 0, ∃ ρ > 0,
    (∀ x ∈ Ioc b v, G.Equilibrium S r x ∧ DifferentiableAt ℝ m x ∧
      Comparable C (m x) ((x-b)^θ) ∧ Comparable C (deriv m x) ((x-b)^(θ-1)) ∧
      ‖G.equilibrium S x‖ < ρ ∧
      ∀ y : Vec s, ‖y‖ < ρ → S.D.field x y 0 = 0 → 0 < S.D.l₀ x y → y = G.equilibrium S x) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      |a t - p * |S.D.α| * t^S.D.n| ≤ C * t^S.D.n * t^θ
end Graph

/-! ## The frozen division and the prefactor in (J.3)–(J.4) -/
namespace Graph
variable {s : ℕ} (G : Graph s) (S : Shot s)
/-- Frozen difference quotient for h, also used for the clock correction g.
Use the derivative ratio at m = m_* > 0. An isolated zero endpoint has no integral weight. -/
def divided (F : Surface ℝ) (x m : ℝ) :=
  let a := G.branch S x
  if m = a ∧ 0 < a then deriv (F 0 x) a / G.unstable S x
  else (F 0 x m - F 0 x a) / G.f S 0 x m
/-- The vertical integral in (J.3). -/
def U (F : Surface ℝ) (x m : ℝ) :=
  ∫ z in G.branch S x..m, G.divided S F x z
/-- First-order correction along the branch, with f₁ kept even for the clock. -/
def along (F : Surface ℝ) (x : ℝ) :=
  let m := G.branch S
  Surface.first F x (m x) +
    G.divided S F x (m x) * (deriv m x - Surface.first (G.f S) x (m x))
/-- Both pieces of L in (J.4). -/
def L (F : Surface ℝ) (t : ℝ) :=
  let x := S.D.X t
  G.U S F x (G.level S x) + ∫ y in S.D.P.b..x, G.along S F y
/-- Integrability and removability for the quotient actually used by the prefactor. -/
def Division (F : Surface ℝ) (T : ℝ) :=
  let b := S.D.P.b
  let v := S.D.X T
  IntervalIntegrable (G.along S F) volume b v ∧ ContinuousOn (G.L S F) (Icc 0 T) ∧
  ∀ x ∈ Icc b v, let a := G.branch S x
    IntervalIntegrable (G.divided S F x) volume a (G.level S x) ∧
    (b < x → ContinuousAt (G.divided S F x) a) ∧
    ∀ z ∈ Ioc a (G.level S x), 0 < G.f S 0 x z
/-- B(t) computed from the graph, with no ε argument. -/
def B (t : ℝ) :=
  let x := S.D.X t
  let m := G.level S x
  let p := S.D.p
  deriv S.D.X t * G.f S 0 x m / ((p:ℝ) * S.D.c * m^(p+1)) *
    Real.exp (p * (∫ y in S.D.P.b..x, S.D.P.transport y) - G.L S (G.h S) t)
/-- Positive continuous prefactor on the entire interval, with its exact zero-time value. -/
def Prefactor (T : ℝ) :=
  G.Division S (G.h S) T ∧ ContinuousOn (G.B S) (Icc 0 T) ∧
  (∀ t ∈ Icc (0 : ℝ) T, 0 < G.B S t) ∧ G.B S 0 = 1/(S.D.p : ℝ)
end Graph

/-! ## Nearly critical heights. T is the fixed observation parameter T₀. -/
namespace Shot
variable {s : ℕ} (S : Shot s)
/-- Relative separation Δ(t), formed with the exact heights. -/
def delta (T e t : ℝ) := S.excess T e (S.target e t)
/-- Local width truncated at the observation endpoint. -/
def width (T e t : ℝ) := min (S.w e / (1+t/S.w e)^(S.D.n-1)) (T-t)
end Shot

namespace Graph
variable {s : ℕ} (G : Graph s) (S : Shot s)
/-- The integrand built from the frozen prefactor and the true branch action. -/
def kernel (e t : ℝ) :=
  G.B S t / (S.w e * S.J (t/S.w e)) * Real.exp (-G.I S t/e)
/-- A_ε(t) in the height inversion. -/
def A (T e t : ℝ) := ∫ u in t..T, G.kernel S e u
/-- Clipping at the left endpoint is needed even for d = d₀. -/
def estimate (T e d : ℝ) :=
  let v := Real.log (d/S.target e T)
  if v ≤ G.A S T e 0 then Classical.epsilon fun t => t ∈ Icc 0 T ∧ G.A S T e t = v
  else 0
/-- Order-one correction on the actual orbit and the projected variation, (J.5)–(J.6). -/
def Variation (e t tol : ℝ) :=
  let d := S.target e t
  let x := S.D.X t
  let p := S.D.p
  let q := fun u => G.h S e u (S.m e d u) - G.h S 0 u (G.branch S u)
  let L := G.L S (G.h S) t
  IntervalIntegrable q volume S.left x ∧
    |(∫ u in S.left..x, q u) / e - L| ≤ tol ∧
    0 < S.j e d x ∧ 0 < S.M e d x ∧
    |Real.log (S.j e d x * S.M e d x ^ p / G.level S x ^ (p+1)) -
        (G.I S t + p*S.D.P.S x)/e - L| ≤ tol
/-- Uniform log derivative up to both endpoints and relative integrated law up to T. -/
def Separation (T e C tol : ℝ) :=
  let a := G.A S T e
  let I := Icc 0 T
  let Δ := S.delta T e
  StrictAntiOn Δ I ∧ Δ T = 0 ∧
  ContinuousOn (G.kernel S e) I ∧ StrictAntiOn a I ∧ a T = 0 ∧
  (∀ t ∈ I, G.Variation S e t tol ∧
    let v := derivWithin (fun u => Real.log (S.target e u)) I t
    |(-v) * S.w e * S.J (t/S.w e) * Real.exp (G.I S t/e) - G.B S t| ≤ tol) ∧
  (∀ t ∈ Ico (0:ℝ) T, 0 < Δ t ∧ 0 < a t ∧
    |Real.log (1+Δ t) / a t - 1| ≤ tol ∧
    Comparable C (Δ t) (Real.exp (-G.I S t/e) * S.width T e t / S.w e))
/-- Existence and accuracy of the clipped inverse all the way to zero width. -/
def Inversion (T e tol : ℝ) :=
  ∀ d ∈ Icc (S.target e T) (S.target e 0),
    let v := Real.log (d/S.target e T)
    let a := G.A S T e
    let h := G.estimate S T e d
    h ∈ Icc 0 T ∧ (v ≤ a 0 → a h = v ∧ ∀ z ∈ Icc (0:ℝ) T, a z = v → z = h) ∧
    (a 0 < v → h = 0) ∧ ∃ t ∈ Icc (0:ℝ) T, S.Hit e d t ∧
      (S.target e T < d → t < T ∧ |h-t| ≤ tol*S.width T e t) ∧
      (d = S.target e T → h = T ∧ t = T)
end Graph

namespace Graph
variable {s : ℕ} (G : Graph s) (S : Shot s)
/-- All positive approaches to the critical height. The inverse action is specified by
its unique root, including equality with I(T), overshoot and infinite limiting cost. -/
def Limits (T : ℝ) :=
  ∀ e d : ℕ → ℝ, NullSeq e →
    let Δ := fun i => S.excess T (e i) (d i)
    let cost := fun i => -(e i) * Real.log (Δ i)
    Tendsto Δ atTop (𝓝[>] (0:ℝ)) →
      ∃ t : ℕ → ℝ,
        (∀ᶠ i in atTop, t i ∈ Icc 0 T ∧ S.Hit (e i) (d i) (t i)) ∧
        (∀ h ≥ 0, Tendsto cost atTop (𝓝 h) →
          (∃ u ∈ Icc 0 T, G.I S u = min h (G.I S T) ∧
            (∀ v ∈ Icc 0 T, G.I S v = min h (G.I S T) → v = u) ∧
            Tendsto t atTop (𝓝 u)) ∧
          (h = 0 → Tendsto
            (fun i => t i / (S.w (e i) *
              (logScale (Δ i) / (S.D.p * |S.D.α|)) ^ (1/(S.D.n:ℝ))))
            atTop (𝓝 1))) ∧
        (Tendsto cost atTop atTop → Tendsto t atTop (𝓝 T))
/-- The uniform law uses one comparison constant before the arbitrary small tolerance. -/
def LateLaw (r T : ℝ) :=
  S.MassData ∧ G.Branch S r T ∧ G.Prefactor S T ∧ G.Limits S T ∧
  ∀ ω₀, Allowance ω₀ → ∃ C > 0, ∀ tol > 0, Small fun e =>
    S.Thresholds T ω₀ e ∧ S.Tune T e C ∧
    G.Separation S T e C tol ∧ G.Inversion S T e tol ∧
    ∀ d, Wide ω₀ e d →
      (S.excess T e d = 0 → S.Hit e d T) ∧ (S.excess T e d < 0 → S.NoHit e d T)
end Graph

/-- Theorem 9.4, with the branch, its action, the exact prefactor and both shooting sections. -/
def LateSpec : Prop :=
  ∀ s : ℕ, ∀ D : Feedback s, ∀ fromU, D.Admissible fromU → 0 < D.c → Even D.n →
    Shot.Outer D fromU fun S => ∃ G : Graph s, ∃ r, G.Local S r ∧
      S.Inner fun T => G.Levels S r T ∧ G.LateLaw S r T

/-! ## Physical elapsed time through a local nonlinear hit -/

/-- The clock rate in ε T′ = k(x,y,ε). -/
structure Timer (s : ℕ) where
  k : ℝ → Vec s → ℝ → ℝ

namespace Timer
variable {s : ℕ} (K : Timer s) (S : Shot s) (G : Graph s)
/-- Smoothness and positivity on a neighborhood of the relevant zero section. -/
def Regular (D : Feedback s) (fromU : Bool) :=
  let a := if fromU then D.P.u else D.P.b
  let f := fun z : ℝ × Vec s × ℝ => K.k z.1 z.2.1 z.2.2
  SmoothNear f (Icc a D.P.b ×ˢ {0} ×ˢ {0}) ∧ ∀ x ∈ Icc a D.P.b, 0 < K.k x 0 0
/-- The clock along the actual trajectory, measured from the shooting section. -/
def elapsed (e d x : ℝ) := (∫ z in S.start..x, K.k z (S.y e d z) e) / e
/-- Clock integral on the zero section, with ε retained. -/
def baseline (e x : ℝ) := ∫ z in S.start..x, K.k z 0 e
/-- Exit state, time estimate, and exact equality when the clock is state independent. -/
def Exit (e d t C : ℝ) :=
  let x := S.D.X t
  let q := S.length e d + max t 0
  let rate := fun z => K.k z (S.y e d z) e
  t ∈ Icc (-S.T₁) S.T₁ ∧ K.elapsed S e d S.start = 0 ∧
    ContinuousOn rate (Icc S.start x) ∧
    ContinuousOn (fun z => K.k z 0 e) (Icc S.start x) ∧
    (∀ z ∈ Icc S.start x, 0 < rate z ∧ HasDerivAt (K.elapsed S e d) (rate z/e) z) ∧
    ‖S.y e d x - G.Y 0 x (G.level S x)‖ ≤ C*e ∧
    |e * K.elapsed S e d x - K.baseline S e x| ≤ C * q^(1+S.power) ∧
    (EqOn rate (fun z => K.k z 0 e) (Icc S.start x) →
      e * K.elapsed S e d x = K.baseline S e x)
/-- T_* includes time on the ε = 0 nonzero branch. -/
def reference (e t : ℝ) :=
  let x := S.D.X t
  K.baseline S e x / e +
    (∫ u in S.D.P.b..x, (K.k u (G.equilibrium S u) 0 - K.k u 0 0)) / e
/-- The difference T_exit − T(start) − T_*, with d_t computed by shooting. -/
def extra (e t : ℝ) :=
  K.elapsed S e (S.target e t) (S.D.X t) - K.reference S G e t
/-- Clock slope tested on the oriented column. -/
def slope (x : ℝ) := fderiv ℝ (fun y => K.k x y 0) 0 (S.D.r₀ x)
/-- Q in Appendix J. -/
def Q (x : ℝ) := K.slope S x / G.coeff S 0 x 0
/-- g_ε in the integration by parts for p = 1. -/
def g (e x m : ℝ) :=
  K.k x (G.Y e x m) e - K.k x 0 e - K.Q S G x * m * G.coeff S e x m
/-- Interior integrand in (J.7). The value of log m_* at b has measure zero. -/
def interior (x : ℝ) :=
  deriv (K.Q S G) x * (Real.log (G.branch S x) - ∫ z in S.D.P.b..x, S.D.P.transport z)
/-- The complete expression up to o(1) in (J.7), using the same f₀ and f₁ as (J.4). -/
def correction (e t : ℝ) :=
  let b := S.D.P.b
  let x := S.D.X t
  G.L S (K.g S G) t - K.Q S G b * Real.log (S.δ * S.target e t) +
    K.Q S G x * (Real.log (G.level S x) - ∫ z in b..x, S.D.P.transport z) -
    ∫ z in b..x, K.interior S G z
end Timer

namespace Timer
variable {s : ℕ} (K : Timer s) (S : Shot s) (G : Graph s)
/-- Both the logarithmic term with bounded remainder and the uniform constant formula. -/
def Quadratic (r T : ℝ) :=
  let b := S.D.P.b
  let v := S.D.X T
  (∀ x ∈ Icc b v, 0 < G.coeff S 0 x 0 ∧ DifferentiableAt ℝ (K.Q S G) x) ∧
  IntervalIntegrable (K.interior S G) volume b v ∧
  (∃ ρ > 0, ∃ C > 0, Surface.Expansion (K.g S G) 2 b v r ρ C) ∧
  G.Division S (K.g S G) T ∧ ∃ C > 0, ∀ tol > 0, Small fun e => ∀ t ∈ Icc (0:ℝ) T,
    |K.extra S G e t - S.power * K.slope S b / S.D.c * logScale (S.w e)| ≤ C ∧
    |K.extra S G e t - K.correction S G e t| ≤ tol
/-- Integrand for p > 1. The argument Jtop is J(τ) or J(∞). -/
def difference (S : Shot s) (Jtop u : ℝ) :=
  let p := (S.D.p : ℝ)
  let c := S.D.c
  let a := S.D.α
  let n := S.D.n
  Real.exp (a*u^n) / (p*c*(Jtop-S.J u))^(1/p) - (n*|a|/c)^(1/p) * (max u 0)^S.power
/-- Integral over the exact limiting domain, including the improper case τ = ∞. -/
def IntegralLimit (z : ℕ → ℝ) (Jtop : ℝ) (U : Set ℝ) :=
  (∀ u ∈ U, S.J u < Jtop) ∧ IntegrableOn (difference S Jtop) U ∧
    Tendsto z atTop (𝓝 (K.slope S S.D.P.b * ∫ u in U, difference S Jtop u))
/-- Every sequence of late hits with a finite or infinite limiting scaled time. -/
def Higher (T : ℝ) :=
  ∀ e t : ℕ → ℝ, NullSeq e → (∀ᶠ i in atTop, t i ∈ Icc 0 T) →
    let τ := fun i => t i / S.w (e i)
    let z := fun i => e i / S.w (e i) ^ (1+S.power) * K.extra S G (e i) (t i)
    (∀ a ≥ 0, Tendsto τ atTop (𝓝 a) → K.IntegralLimit S z (S.J a) (Iio a)) ∧
    (Tendsto τ atTop atTop → K.IntegralLimit S z S.Jinf univ)
/-- The same graph supplies the state, prefactor and clock. -/
def Law (r T : ℝ) :=
  G.Levels S r T ∧
  (∀ ω₀, Allowance ω₀ → ∃ C > 0, Small fun e =>
    ∀ d, Wide ω₀ e d → ∀ t ≤ T, S.Hit e d t → -T < t ∧ K.Exit S G e d t C) ∧
  (Even S.D.n → G.LateLaw S r T ∧
    ContinuousOn (fun x => K.k x (G.equilibrium S x) 0 - K.k x 0 0)
      (Icc S.D.P.b (S.D.X T)) ∧
    (S.D.p = 1 → K.Quadratic S G r T) ∧ (1 < S.D.p → K.Higher S G T))
end Timer

/-- Corollary 9.5 with both choices of initial section in Corollary 9.6. -/
def ClockSpec : Prop :=
  ∀ s : ℕ, ∀ D : Feedback s, ∀ fromU, D.Admissible fromU → 0 < D.c →
    ∀ K : Timer s, K.Regular D fromU →
    Shot.Outer D fromU fun S => ∃ G : Graph s, ∃ r, G.Local S r ∧
      S.Inner fun T => (∀ ω₀, Allowance ω₀ → S.MassLaw T ω₀) ∧ K.Law S G r T

/-! ## Passage into a regular terminal interval with a multiple zero -/
namespace Passage
variable {n d m : ℕ} (P : Passage n d m)
/-- The first physical system ends at u. The b and ν slots are unused. -/
def Upstream :=
  P.v = P.u ∧ Fields ({0} : Set (Vec 0)) (fun _ => P) ∧
    Rates ({0} : Set (Vec 0)) (fun _ => P) ∧ ∃ γ > 0, P.EntrySide γ
/-- Join actions and leading orientations at u. No evolving w is used thereafter. -/
def Fits (B : Contact n) :=
  B.u = P.u ∧ B.S B.u = P.S P.u ∧ B.A 0 B.u = P.A₀ P.u ∧ B.r B.u = P.r P.u
/-- Continue from the actual fast state on the joining section. -/
def feed (B : Contact n) (δ : ℝ) :=
  { B with input := fun e => (P.incoming δ e).y P.u }
/-- Product at u including the order of the first nonzero entrance coefficient. -/
def currentK (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) (e : ℝ) :=
  P.K X δ e (P.incidentAt X δ j e) P.u
/-- The first line of (2.20) under upstream assumptions alone. -/
def IncomingMatch (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) :=
  ∃ C > 0, ∃ ξ > 0, Small fun e =>
    let k := P.currentK X δ j e
    let z := Real.exp (-P.action e P.u/e) • (P.incoming δ e).y P.u
    ‖z - k • P.r P.u‖ ≤ C * (e*|k| + Real.exp (-ξ/e))
/-- Transmission (8.3), both tests (8.2), and the actual height comparison (8.9). -/
def IncomingHeight (B : Contact n) (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) :=
  let D := P.feed B δ
  let K := P.currentK X δ j
  (Small fun e => K e ≠ 0) →
    Tendsto (fun e => e * Real.log |K e|) (𝓝[>] 0) (𝓝 0) →
    D.Controlled ∧ ∃ C > 0, Small fun e =>
      let shift := (P.action e P.u - P.S P.u)/e
      let a := Real.exp shift * K e
      let b := (|K e|/δ) * Real.exp (shift + ∫ x in D.u..D.b, D.transport x)
      D.Linear e ∧ a ≠ 0 ∧ 0 < b ∧
        ‖D.Z e D.u - a • P.r P.u‖ ≤ C*e*|a| ∧ |D.height δ e / b - 1| ≤ C*e
end Passage

/-- The entrance-to-contact implication in §8.1. Earlier exclusions and jet validity are
conclusions. The positive terminal rate in Theorem 2.5 is absent at contact. -/
def BridgeSpec : Prop :=
  ∀ n d m : ℕ, ∀ P : Passage n d m, P.Upstream →
    ∃ ρ > 0, P.Chart ρ ∧ ∀ X, Stop X ρ →
      (∃ l, P.Short X l) ∧ ∃ C₀ > 0, Small fun δ =>
        P.FrozenData δ C₀ ∧ (∃ r > 0, P.EntryData X δ r) ∧ P.JetData X δ ∧
        (∃ C > 0, ∃ ξ > 0, Small fun e =>
          let Y := P.incoming δ e
          P.Travels δ e P.u Y ∧ Enters Y.y P.a δ ∧ Inside Y.y δ P.a P.u ∧
            P.LinearData X δ e C ξ) ∧
        (∀ l, P.Short X l → P.Projected X δ l ∧
          ∃ C > 0, ∃ ξ > 0, Small fun e => P.Through X δ e l C ξ) ∧
        ∀ j, (∃ β > 0, P.Order X δ j β) → P.IncomingMatch X δ j ∧
          ∀ k, ∀ B : Contact n, B.Regular k → P.Fits B → P.IncomingHeight B X δ j

end ReturnLaws
end
