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

/-! ## Coefficients of actual smooth functions -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Right Taylor coefficient in ε, with the factorial included. -/
def coeff (i : ℕ) (f : ℝ → E) := (i.factorial : ℝ)⁻¹ • iteratedDerivWithin i f (Ici 0) 0
end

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
/-- Original system in x, with the full complex phase. -/
def field (e ν : ℝ) : Planes.Field := fun x y =>
  pair ((-1 + I*(1+ν)) * y 0 + e * D.B (x+1) * y 1)
       (e * D.C (x+1) * y 0 + (x+I) * y 1)
/-- Solution from −3. -/
def Y (e ν : ℝ) := Planes.flow (D.field e ν) e (-3) (pair 1 0)
/-- First radius hit, allowing the observation section itself. -/
def Hit (e ν x : ℝ) := x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x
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

/-! The following are the only intentional holes in this module. -/

/-- Proposition 5.5, the smooth-data limitation. Unproved statement for review. -/
theorem smoothFrequency : Oscillator.SmoothSpec := by sorry

end ReturnLaws
end
