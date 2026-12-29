module

public import Statement
public import Proofs.ReturnClockShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Physical time with explicit residual in the phase -/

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

def clockCost (M δ : ℝ) := timeCost M δ + moveCost M δ + M^2*shapeCost M δ

theorem clockCost_pos (hm : 1 ≤ M) (hd : 0 < δ) : 0 < clockCost M δ := by
  have := timeCost_pos hm δ
  have := move_pos (one_pos.trans_le hm) δ
  have := shape_pos hm hd
  unfold clockCost
  positivity

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem endpoint_term (hk : |κ₀ s| ≤ M) :
    |κ₀ s*(x-s-e*((D i).out δ s σ).2)| ≤ M*(M*(shapeCost M δ*e^2+|(D i).pivot δ e s-z|)) := by
  rw [abs_mul]
  exact mul_le_mul hk h.position (abs_nonneg _) h.ray.pos.le

theorem elapsed {T : ℝ → ℝ} (hh : R.History X i M δ e W Y)
    (hb : R.PrimitiveBounds r M σ) (hk : |κ₀ s| ≤ M)
    (ht : (D i).Travels δ e x ⟨W,Y,T⟩) :
    e*|T x-(D i).clock δ e s σ| ≤ clockCost M δ*e^2 + M^2*|(D i).pivot δ e s-z| := by
  have he := h.ray.step.1
  have hm : T x = (∫ t in (D i).a..x, κ t)/e :=
    ht.time_eq h.chart.1 (R.cont hh.mem (h.motion hh))
  have hc : e*((D i).clock δ e s σ) = (∫ t in (D i).a..s, κ₀ t) + e*κ₀ s*((D i).out δ s σ).2 +
      e*(∫ t in (D i).a..s, κ₁ t) + e*(D i).Jin δ + e*(D i).Jout δ s σ := by
    unfold Passage.clock
    simp only [mul_add,mul_div_cancel₀ _ he.ne',mul_assoc]
  rw [show e*|T x-(D i).clock δ e s σ| = |e*(T x-(D i).clock δ e s σ)| by rw [abs_mul,abs_of_pos he],
    mul_sub,hm,mul_div_cancel₀ _ he.ne',hc]
  have h₁ := abs_le.mp (h.unscaled hh hb)
  have h₂ := abs_le.mp (h.rebase hh.expansion)
  have h₃ := abs_le.mp (h.endpoint_term hk)
  unfold clockCost
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1],by linarith only [h₁.2,h₂.2,h₃.2]⟩

end Aim
end Plant
end Passage
end ReturnLaws
