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

/-! The following are the only intentional holes in this module. -/

/-- Theorem 2.5 and constructions in §§2–3. Unproved statement for review. -/
theorem firstReturn : ReturnSpec := by sorry

/-- Construction 3.3, Lemma 3.4 and Corollary 3.7. Unproved statement for review. -/
theorem finiteEntrance : WeakSpec := by sorry

end ReturnLaws
end
