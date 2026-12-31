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
/-- Linear map associated with an array of entries. -/
def op (f : Fin n → Fin n → ℝ) : Op n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (Matrix.of f)
/-- Outer product of a column and a row. -/
def outer (v : Vec n) (l : Row n) : Op n := l.smulRight v
/-- Picard summands for ε U' = A U, integrated in chronological order. -/
def picard (A : ℝ → Op n) (e s : ℝ) : ℕ → ℝ → Op n
  | 0, _ => 1
  | j+1, x => (1/e) • ∫ t in s..x, A t * picard A e s j t
/-- Fundamental matrix, defined from the coefficient by its integral series. -/
def evol (A : ℝ → Op n) (e x s : ℝ) : Op n := ∑' j, picard A e s j x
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
/-- The ε-scaled real differential equation on the closed interval. -/
def ODE (A : Field) (e a b : ℝ) (Y : ℝ → Planes) :=
  ∀ x ∈ Icc a b, HasDerivWithinAt Y ((1/e) • A x (Y x)) (Icc a b) x
/-- Convergence and unique Cauchy data on the interval, required of the solution series. -/
def Actual (A : Field) (e a b : ℝ) :=
  ∀ s ∈ Icc a b, ∀ z, let Y := flow A e s z
    Y s = z ∧ ODE A e a b Y ∧ (∀ x ∈ Icc a b, Summable (fun j => ‖term A e s z j x‖)) ∧
    ∀ W, W s = z → ODE A e a b W → EqOn W Y (Icc a b)
end Planes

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

/-! The following are the only intentional holes in this module. -/

/-- Lemma 5.3. Unproved statement for review. -/
theorem terminalPlanes : Oscillator.TestSpec := by sorry

/-- Theorem 5.2. Unproved statement for review. -/
theorem frequencySelection : Oscillator.FrequencySpec := by sorry

/-- Corollary 5.4. Unproved statement for review. -/
theorem complexZeros : Oscillator.ZeroSpec := by sorry

end ReturnLaws
end
