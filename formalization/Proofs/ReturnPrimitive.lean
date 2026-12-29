module

public import Statement
public import Proofs.ReturnVelocity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform differentiable primitives of the frozen clock and slow rates -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {B p : ℝ}

local notation "Ω" => Passage.wave (D i) δ e z
local notation "Z₀" => (Passage.reference (D i) δ e χ)
local notation "α₀" => axis D i

def slab (K : Set (Vec q)) (D : Vec q → Passage n d m) (r : ℝ) :=
  pins K D ×ˢ Icc (0:ℝ) r

def meanRate (R : Plant K D γ ρ) (σ : ℝ) (u : Launch q n d × ℝ) : Output n d :=
  ∫ s in (0:ℝ)..1, R.density σ (u.1,u.2*s)

def accumulated (R : Plant K D γ ρ) (σ : ℝ) (u : Launch q n d × ℝ) : Output n d :=
  ∫ s in (0:ℝ)..u.2, R.density σ (u.1,s)

theorem accumulated_eq (R : Plant K D γ ρ) (σ : ℝ) :
    R.accumulated σ = fun u => u.2 • R.meanRate σ u := by
  funext u
  unfold meanRate
  rw [intervalIntegral.smul_integral_comp_mul_left (fun t => R.density σ (u.1,t)),mul_zero,mul_one]
  rfl

structure PrimitiveBounds (R : Plant K D γ ρ) (r M σ : ℝ) : Prop where
  avg : Tracking.Control (slab K D r) (R.meanRate σ) M
  full : Tracking.Control (slab K D r) (R.accumulated σ) M

variable {a₀ : Launch q n d} {u : Launch q n d × ℝ}
namespace Region
variable (h : R.Region r)
include h

theorem mean_cd (hs : |σ| = 1) (hu : u ∈ slab K D r) :
    ContDiffAt ℝ ∞ (R.meanRate σ) u := by
  apply smooth_average (a := 0) (b := 1)
    (F := fun (b : Launch q n d × ℝ) t => R.density σ (b.1,b.2*t))
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hm : u.2*t ∈ Icc 0 r :=
    ⟨mul_nonneg hu.2.1 ht.1,(mul_le_of_le_one_right hu.2.1 ht.2).trans hu.2.2⟩
  exact (density_cd (h.along hu.1 hs hm).valid).comp (u,t)
    (f := fun z : (Launch q n d × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) (by fun_prop)

theorem accumulated_cd (hs : |σ| = 1) (hu : u ∈ slab K D r) :
    ContDiffAt ℝ ∞ (R.accumulated σ) u := by
  rw [accumulated_eq]
  exact contDiffAt_snd.smul (h.mean_cd hs hu)

theorem accumulated_deriv (hs : |σ| = 1) (hu : (a₀,z) ∈ slab K D r) :
    deriv (fun t => R.accumulated σ (a₀,t)) z = R.density σ (a₀,z) := by
  have hc : ContinuousOn (fun t => R.density σ (a₀,t)) (Icc 0 r) := by
    intro t ht
    exact ((density_cd (h.along hu.1 hs ht).valid).continuousAt.comp
      (f := fun t => (a₀,t)) (by fun_prop)).continuousWithinAt
  have ht := Volterra.primitive hc (left_mem_Icc.mpr h.pos.le) hu.2
  have hd : DifferentiableAt ℝ (fun t => R.accumulated σ (a₀,t)) z :=
    ((h.accumulated_cd hs hu).differentiableAt (by simp)).comp z
      (f := fun t => (a₀,t)) (by fun_prop)
  have hv := uniqueDiffOn_Icc h.pos _ hu.2
  exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin hv).symm.trans (ht.derivWithin hv)

theorem primitives_sign (hs : |σ| = 1) :
    ∀ᶠ M in atTop, R.PrimitiveBounds r M σ := by
  have hh : IsCompact (slab K D r) := (pins_compact R.base h.side).prod isCompact_Icc
  filter_upwards [Tracking.control (f := R.meanRate σ) hh (fun _ hu => h.mean_cd hs hu),
    Tracking.control (f := R.accumulated σ) hh (fun _ hu => h.accumulated_cd hs hu)] with M hm hf
  exact ⟨hm,hf⟩

theorem primitives : ∀ᶠ M in atTop, ∀ σ : ℝ, |σ| = 1 → R.PrimitiveBounds r M σ := by
  filter_upwards [h.primitives_sign (σ := 1) (by norm_num),h.primitives_sign (σ := -1) (by norm_num)]
    with M hp hn σ hs
  rcases (abs_eq one_pos.le).mp hs with rfl|rfl
  · exact hp
  exact hn

end Region
end Plant
end Passage
end ReturnLaws
