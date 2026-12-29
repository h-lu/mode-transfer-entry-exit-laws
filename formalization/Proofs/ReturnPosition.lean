module

public import Statement
public import Proofs.ReturnAim

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Position at second order with an additive error in the target phase -/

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

local notation "ℓ" => (Plant.level R r δ σ (α₀ s))

def shapeCost (M δ : ℝ) := (M*reach M δ+M)*reach M δ + 2*spread M δ/(δ/4)

theorem shape_pos (hm : 1 ≤ M) (hd : 0 < δ) : 0 < shapeCost M δ := by
  have := spread_pos hm δ
  have := reach_pos (one_pos.trans_le hm) δ
  unfold shapeCost
  positivity

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem log_error : |Real.log (Ω x) - Real.log ℓ| ≤ 2*spread M δ/(δ/4)*e := by
  have hd : 0 < δ/4 := by have := h.room.pos; positivity
  apply (log_distance hd h.lower h.level_lower).trans
  exact (div_le_div_of_nonneg_right h.level_error hd.le).trans_eq (by ring)

theorem linear_error :
    |(D i).pivot δ e x - (D i).pivot δ e s - (D i).lam s*(x-s)| ≤
      (M*reach M δ+M)*reach M δ*e^2 := by
  have hp := h.ray.pos
  have he := h.ray.step.1
  have hr := reach_pos hp δ
  apply (h.ray.ramp.taylor h.ray.geometry.slope h.target h.range).trans
  exact (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left h.location hp.le) _)
    h.location (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem raw_position :
    |(D i).lam s*(x-s-e*((D i).out δ s σ).2)| ≤ shapeCost M δ*e^2+|(D i).pivot δ e s-z| := by
  let u := (D i).pivot δ e x - (D i).pivot δ e s - (D i).lam s*(x-s)
  have he : (D i).lam s*(x-s-e*((D i).out δ s σ).2) =
      (e*(Real.log (Ω x) - Real.log ℓ) - u) - ((D i).pivot δ e s-z) := by
    dsimp only [u]
    rw [mul_sub e,← wave_log _ _ _ _ h.ray.step.1,← h.log_level]
    ring
  rw [he]
  apply (abs_sub ..).trans
  apply add_le_add_left
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos h.ray.step.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.log_error h.ray.step.1.le)
    h.linear_error).trans_eq (by unfold shapeCost; ring)

theorem position :
    |x-s-e*((D i).out δ s σ).2| ≤ M*(shapeCost M δ*e^2+|(D i).pivot δ e s-z|) := by
  have he := h.raw_position
  rw [abs_mul,abs_of_pos h.hit.rate] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) (h.ray.ramp.base s h.target).1).trans
    ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left he h.ray.pos.le))

end Aim
end Plant
end Passage
end ReturnLaws
