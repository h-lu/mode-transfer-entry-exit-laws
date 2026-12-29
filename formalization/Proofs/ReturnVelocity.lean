module

public import Statement
public import Proofs.ReturnContact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Velocity, clock and displacement error with an integrable exponential weight -/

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

local notation "β₀" => (fun t => R.beam (α₀ t,σ*Ω t))
local notation "V₀" => (fun t => R.values i 0 t (Passage.w₀ (D i)) (β₀ t))
local notation "V₁" => (fun t => R.values i e t (W t) (Y t))

def departure (M : ℝ) := M * (followCost M + 2*(followCost M+M) + 1)

theorem departure_pos (hm : 1 ≤ M) : 0 < departure M := by
  have := follow_pos hm
  unfold departure
  positivity
namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

theorem beam_bound (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    ‖β₀ t‖ ≤ 2*Ω t := by
  have hh := h.branch.size_beam (h.place ht hw)
  rwa [h.orient] at hh

theorem velocities (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (hd : Room r M δ e ρ) :
    ‖V₁ t - V₀ t‖ ≤ departure M * (e*Ω t + e^2) := by
  have hp := h.pos
  have hK := follow_pos h.field.size
  have he := h.step.1
  have ho := wave_pos (D i) δ e z t
  have hg : ‖point D i t e (W t) - (α₀ t).1‖ ≤ (followCost M+M)*e := by
    rw [point_gap,abs_of_pos he]
    exact max_le (le_mul_of_one_le_left he.le (by linarith [h.field.size])) (h.slow_bound ht hw hd.paid)
  have hs := h.field.by_site (point D i t e (W t)) (α₀ t).1 (β₀ t)
  have hv := hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left (h.beam_bound ht hw) hp.le)
    hg (norm_nonneg _) (by positivity))
  have hf := (h.field.by_state i e t (W t) (Y t) (β₀ t)).trans
    (mul_le_mul_of_nonneg_left (h.fast_close ht hw hd.paid) hp.le)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (R.values i e t (W t) (β₀ t)) _).trans
  apply (add_le_add hf hv).trans
  unfold departure
  linarith only [show 0 ≤ M*e*Ω t from by positivity,
    show 0 ≤ M*(followCost M+2*(followCost M+M))*e^2 from by positivity]

theorem near_star (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (hd : Room r M δ e ρ) :
    ‖W t - (D i).star X δ e‖ ≤ e*followCost M*Ω t + e^2 :=
  (norm_sub_le_norm_sub_add_norm_sub _ ((Z₀).1 t) _).trans
    (add_le_add (h.close ht hw hd.paid).2 (h.near _ ht).2.1)

theorem frozen_fast (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    (V₀ t).2.2 = (D i).F t (D i).w₀ (β₀ t) 0 :=
  congrArg (fun u => u.2.2) (R.excess_actual h.mem (h.side.entry.finish ht).1
    (left_mem_Icc.mpr R.radius.le) (mem_closedBall_self R.radius.le)
    (mem_closedBall_zero_iff.mpr (h.branch.usable (h.place ht hw)).small.le))

end Ray
namespace Contact
variable (h : R.Contact X i r M δ e χ z σ W Y p x)
include h

theorem speed_error : ‖(V₁ x).2.2 - (V₀ x).2.2‖ ≤ 2*departure M*e := by
  have hh := h.ray.velocities h.range h.amplitude h.room
  have he := h.ray.step.1
  have ht := mul_le_of_le_one_right he.le (h.amplitude.trans h.ray.branch.width)
  have ht' := mul_le_of_le_one_right he.le h.ray.step.2
  have hk : e*Ω x+e^2 ≤ 2*e := by linarith
  rw [Prod.norm_def,Prod.snd_sub,Prod.norm_def,Prod.snd_sub] at hh
  exact (max_le_iff.mp (max_le_iff.mp hh).2).2.trans
    ((mul_le_mul_of_nonneg_left hk (departure_pos h.ray.field.size).le).trans_eq (by ring))

theorem speed_bound : ‖(V₀ x).2.2‖ ≤ 2*M := by
  have hh := h.ray.field.small i 0 x (D i).w₀ (β₀ x)
  have hs : ‖β₀ x‖ ≤ 2 := (h.ray.beam_bound h.range h.amplitude).trans
    (mul_le_of_le_one_right two_pos.le (h.amplitude.trans h.ray.branch.width))
  exact (norm_snd_le (V₀ x).2).trans ((norm_snd_le (V₀ x)).trans
    (hh.trans ((mul_le_mul_of_nonneg_left hs h.ray.pos.le).trans_eq (mul_comm ..))))

end Contact
end Plant
end Passage
end ReturnLaws
