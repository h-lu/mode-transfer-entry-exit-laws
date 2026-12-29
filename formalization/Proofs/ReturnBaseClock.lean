module

public import Statement
public import Proofs.ReturnEntryClock
public import Proofs.ReturnFarClock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Taylor estimate for the clock of the displaced slow solution -/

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

theorem clock_bound (R : Plant K D γ ρ) :
    ∀ᶠ M in atTop, ∀ i ∈ K, ∀ x ∈ Icc (D i).a (D i).v, |(D i).k₀ x| ≤ M := by
  obtain ⟨C,hC⟩ := R.base.sites_compact.exists_bound_of_continuousOn
    (R.smooth.continuous.fst.comp_continuousOn R.base.anchor_cont)
  filter_upwards [eventually_ge_atTop C] with M hm i hi t ht
  rw [← R.tick_frozen hi ht,← Real.norm_eq_abs]
  exact (hC (i,t) ⟨hi,ht⟩).trans hm

namespace History
variable (h : R.History X i M δ e W Y)
include h

theorem base_rate (ht : t ∈ Icc (D i).a (D i).v) :
    |κᵣ t - κ₀ t - e*κ₁ t| ≤ M*e^2 := by
  dsimp only
  rw [R.tick_eq h.mem ht h.star (mem_closedBall_self R.radius.le)
    (Ioc_subset_Icc_self h.motion.eps)]
  exact (h.expansion.second _ ht).2

theorem base_integral (hx : x ∈ Icc (D i).a (D i).v) :
    |(∫ t in (D i).a..x, κᵣ t) - (∫ t in (D i).a..x, κ₀ t) - e*(∫ t in (D i).a..x, κ₁ t)| ≤ M*M*e^2 := by
  have hm := h.expansion.pos
  have hu : uIcc (D i).a x ⊆ Icc (D i).a (D i).v := uIcc_subset_Icc (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  have hh := scalar_integral (a := (D i).a) (b := x) (f := fun t => κᵣ t - κ₀ t - e*κ₁ t)
    (fun _ ht => h.base_rate (hu ht))
  have hr := ((R.steady_cont i e ((D i).star X δ e) _ _).mono hu).intervalIntegrable (μ := volume)
  have h₀ := ((R.k₀_cont h.mem).mono hu).intervalIntegrable (μ := volume)
  have h₁ := (h.expansion.clock.mono hu).intervalIntegrable (μ := volume)
  have hs : IntervalIntegrable (fun t => κᵣ t-κ₀ t) volume (D i).a x := hr.sub h₀
  have hc : IntervalIntegrable (fun t => e*κ₁ t) volume (D i).a x := h₁.const_mul e
  rw [intervalIntegral.integral_sub hs hc,intervalIntegral.integral_sub hr h₀,
    intervalIntegral.integral_const_mul,abs_of_nonneg (sub_nonneg.mpr hx.1)] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ((sub_le_sub_right hx.2 (D i).a).trans
    h.expansion.size) (by positivity)).trans_eq (by ring))

end History
end Plant
end Passage
end ReturnLaws
