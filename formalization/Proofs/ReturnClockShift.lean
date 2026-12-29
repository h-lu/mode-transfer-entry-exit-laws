module

public import Statement
public import Proofs.ReturnCombinedClock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Moving the two regular clock integrals to the logarithmic root -/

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

def moveCost (M δ : ℝ) := M*(reach M δ)^2 + M*reach M δ

theorem move_pos (hm : 0 < M) (δ : ℝ) : 0 < moveCost M δ := by
  have := reach_pos hm δ
  unfold moveCost
  positivity

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem k₀_change :
    |(∫ t in s..x, κ₀ t) - κ₀ s*(x-s)| ≤ M*(reach M δ)^2*e^2 := by
  have hc := R.k₀_cont h.ray.mem
  have hi := uIcc_subset_Icc h.site h.chart
  have hs (t) (ht : t ∈ uIcc s x) : |κ₀ t-κ₀ s| ≤ M*|x-s| :=
    (h.ray.field.k₀_lip h.ray.mem (hi ht) h.site).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) h.ray.pos.le)
  have hh := scalar_integral (f := fun t => κ₀ t-κ₀ s) hs
  rw [intervalIntegral.integral_sub ((hc.mono hi).intervalIntegrable (μ := volume))
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,mul_comm (x-s)] at hh
  have hv := sq_le_sq' (by linarith only [h.location,abs_nonneg (x-s)] :
    -(reach M δ*e) ≤ |x-s|) h.location
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hv h.ray.pos.le])

theorem k₁_change (ha : (D i).Expansion X δ e M) :
    |∫ t in s..x, κ₁ t| ≤ M*reach M δ*e :=
  (scalar_integral (f := κ₁) (fun _ ht => (ha.first _ (uIcc_subset_Icc h.site h.chart ht)).2)).trans
    ((mul_le_mul_of_nonneg_left h.location h.ray.pos.le).trans_eq (mul_assoc ..).symm)

theorem rebase (ha : (D i).Expansion X δ e M) :
    |(∫ t in (D i).a..x, κ₀ t) + e*(∫ t in (D i).a..x, κ₁ t) -
      ((∫ t in (D i).a..s, κ₀ t) + κ₀ s*(x-s) + e*(∫ t in (D i).a..s, κ₁ t))| ≤ moveCost M δ*e^2 := by
  have hi := uIcc_subset_Icc h.site h.chart
  have hu : Icc (D i).a s ⊆ Icc (D i).a (D i).v := Icc_subset_Icc_right h.site.2
  have hc := R.k₀_cont h.ray.mem
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono hu).intervalIntegrable_of_Icc h.site.1) ((hc.mono hi).intervalIntegrable),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((ha.clock.mono hu).intervalIntegrable_of_Icc h.site.1) ((ha.clock.mono hi).intervalIntegrable)]
  have hh := h.k₀_change
  have he := h.ray.step.1
  have hv := mul_le_mul_of_nonneg_left (h.k₁_change ha) he.le
  unfold moveCost
  have hn := mul_le_mul_of_nonneg_left (neg_le_abs (∫ t in s..x, κ₁ t)) he.le
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (∫ t in s..x, κ₁ t)) he.le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,hv,hn],
    by linarith only [(abs_le.mp hh).2,hv,hp]⟩

end Aim
end Plant
end Passage
end ReturnLaws
