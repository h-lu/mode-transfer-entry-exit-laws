module

public import Statement
public import Proofs.ReturnBaseClock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Clock through first contact, with both end contributions -/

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

def timeCost (M δ : ℝ) := M+2*M^2+farCost M δ

theorem timeCost_pos (hm : 1 ≤ M) (δ : ℝ) : 0 < timeCost M δ := by
  have := far_pos hm δ
  unfold timeCost
  positivity

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem chart : x ∈ Icc (D i).a (D i).v := (h.ray.side.entry.finish h.range).1
theorem site : s ∈ Icc (D i).a (D i).v := (h.ray.side.entry.finish h.target).1

theorem motion (hh : R.History X i M δ e W Y) : (D i).Motion ρ δ e x W Y := by
  have ht := hh.motion
  have ha : (D i).Straight e (D i).u x W Y :=
    (segment_iff hh.mem (Ioc_subset_Icc_self ht.eps)
      (Icc_subset_Icc ht.last.1 h.range.2) (fun _ hu => h.tube hu)).mp
      (h.ray.actual.restrict (Ray.domain h.range))
  refine ⟨h.chart,ht.eps,ht.slow,ht.fast,?_,?_⟩
  · intro t hu
    rcases le_total t (D i).u with hv|hv
    · exact ht.ode t ⟨hu.1,hv⟩
    exact ha t ⟨hv,hu.2⟩
  intro t hu
  rcases le_total t (D i).u with hv|hv
  · exact ht.tube t ⟨hu.1,hv⟩
  exact h.tube ⟨hv,hu.2⟩

theorem unscaled (hh : R.History X i M δ e W Y) (hb : R.PrimitiveBounds r M σ) :
    |(∫ t in (D i).a..x, κ t) - (∫ t in (D i).a..x, κ₀ t) -
      e*((∫ t in (D i).a..x, κ₁ t) + (D i).Jin δ + (D i).Jout δ s σ)| ≤ timeCost M δ*e^2 := by
  let f := fun t => κₑ t - κᵣ t
  have heq := R.tick_motion hh.mem (h.motion hh)
  have hc : ContinuousOn κₑ (Icc (D i).a x) := (R.cont hh.mem (h.motion hh)).congr heq
  have hd : ContinuousOn κᵣ (Icc (D i).a x) := R.steady_cont _ _ _ _ _
  have hf : ContinuousOn f (Icc (D i).a x) := hc.sub hd
  have hau := hh.motion.last.1
  have hux := h.range.1
  have hsum : (∫ t in (D i).a..(D i).u, f t) + (∫ t in (D i).u..x, f t) =
      (∫ t in (D i).a..x, κ t) - (∫ t in (D i).a..x, κᵣ t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((hf.mono (Icc_subset_Icc_right hux)).intervalIntegrable_of_Icc hau)
      ((hf.mono (Icc_subset_Icc_left hau)).intervalIntegrable_of_Icc hux)]
    unfold f
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc h.chart.1)
      (hd.intervalIntegrable_of_Icc h.chart.1),intervalIntegral.integral_congr
        (show EqOn κₑ κ (uIcc (D i).a x) by rw [uIcc_of_le h.chart.1]; exact heq)]
  have h₁ := hh.early
  have h₂ := h.terminal_clock hb
  have h₃ := hh.base_integral h.chart
  dsimp only [f] at hsum
  unfold timeCost
  exact abs_le.mpr ⟨by linarith only [hsum,(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1],
    by linarith only [hsum,(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2]⟩

end Aim
end Plant
end Passage
end ReturnLaws
