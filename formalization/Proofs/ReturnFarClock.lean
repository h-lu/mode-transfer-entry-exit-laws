module

public import Statement
public import Proofs.ReturnIntegral
public import Proofs.ReturnTick

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exit contribution relative to the fixed displaced state -/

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

local notation "κ" => (fun t => Passage.k (D i) t (W t) (Y t) e)
local notation "κₛ" => (fun t => Passage.k (D i) t (Passage.star (D i) X δ e) 0 e)
local notation "κ₀" => (Passage.k₀ (D i))
local notation "κ₁" => (Passage.k₁ (D i) δ)

local notation "κₑ" => (fun t => R.tick i e t (W t) (Y t))
local notation "κᵦ" => (fun t => R.tick i e t (W t) 0)
local notation "κᵣ" => (fun t => R.tick i e t (Passage.star (D i) X δ e) 0)

local notation "β₀" => (fun t => R.beam (α₀ t,σ*Ω t))
local notation "V₀" => (fun t => R.values i 0 t (Passage.w₀ (D i)) (β₀ t))
local notation "V₁" => (fun t => R.values i e t (W t) (Y t))

def farCost (M δ : ℝ) := readCost M δ + M*(followCost M+1)*(M+M)

theorem far_pos (hm : 1 ≤ M) (δ : ℝ) : 0 < farCost M δ := by
  have := follow_pos hm
  have := read_pos hm δ
  unfold farCost
  positivity

theorem steady_cont (R : Plant K D γ ρ) (i : Vec q) (e : ℝ) (w : Vec d) (a b : ℝ) :
    ContinuousOn (fun t => R.tick i e t w 0) (Icc a b) :=
  R.tick_cont i e continuousOn_const continuousOn_const

namespace Contact
variable (h : R.Contact X i r M δ e χ z σ W Y p x)
include h

theorem deviation (ht : t ∈ Icc (D i).u x) :
    |κᵦ t - κᵣ t| ≤ M*(followCost M+1)*(e*Ω t+e^2) := by
  have hh := h.ray.field.state_gap i e t (W t) ((D i).star X δ e) 0
  rw [norm_zero,max_eq_left (norm_nonneg _)] at hh
  have hs := h.ray.near_star (Ray.domain h.range ht) (h.ray.below h.range h.amplitude ht) h.room
  have hm := h.ray.pos
  have he := h.ray.step.1
  have hk := follow_pos h.ray.field.size
  have ho := wave_pos (D i) δ e z t
  exact (hh.trans (mul_le_mul_of_nonneg_left hs hm.le)).trans
    (by linarith only [show 0 ≤ M*e*Ω t from by positivity,
      show 0 ≤ M*followCost M*e^2 from by positivity])

theorem deviation_integral :
    |∫ t in (D i).u..x, κᵦ t - κᵣ t| ≤ M*(followCost M+1)*(M+M)*e^2 := by
  have hm := h.ray.pos
  have hk := follow_pos h.ray.field.size
  have hg := h.ray.ramp.growth h.range (h.amplitude.trans h.ray.branch.width) le_rfl
  have hc := ((R.tick_cont i e h.ray.actual.slow_cont (continuousOn_const (c := (0 : Vec n)))).sub
    (R.steady_cont i e ((D i).star X δ e) _ _)).mono (Ray.domain h.range)
  let f (y : ℝ) := ∫ t in (D i).u..y, κᵦ t - κᵣ t
  have hh : ‖f x‖ ≤ (0+M*(followCost M+1)*(M+M))*e^2 := by
    apply hg.accumulate h.range.1 (by positivity) (by simp [f])
    intro t ht
    refine ⟨_,Volterra.primitive hc (left_mem_Icc.mpr h.range.1) ht,?_⟩
    rw [Real.norm_eq_abs]
    exact h.deviation ht
  rwa [Real.norm_eq_abs,zero_add] at hh

end Contact

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem terminal_clock (hb : R.PrimitiveBounds r M σ) :
    |(∫ t in (D i).u..x, κₑ t - κᵣ t) - e*(D i).Jout δ s σ| ≤ farCost M δ*e^2 := by
  have hs := Ray.domain h.range
  have hm : ContinuousOn (fun t => κᵦ t - κᵣ t) (Icc (D i).u x) := ((R.tick_cont i e h.ray.actual.slow_cont (continuousOn_const (c := (0 : Vec n)))).sub
    (R.steady_cont i e ((D i).star X δ e) _ _)).mono hs
  have hv := h.ray.rates_cont.fst.mono hs
  have he : (fun t => κₑ t - κᵣ t) = fun t => (V₁ t).1 + (κᵦ t - κᵣ t) := by
    funext t
    rw [← tick_excess]
    abel
  rw [he,intervalIntegral.integral_add (hv.intervalIntegrable_of_Icc h.range.1)
    (hm.intervalIntegrable_of_Icc h.range.1),add_sub_right_comm]
  exact (abs_add_le ..).trans ((add_le_add (h.clock_change hb) h.deviation_integral).trans_eq
    (by unfold farCost; ring))

end Aim
end Plant
end Passage
end ReturnLaws
