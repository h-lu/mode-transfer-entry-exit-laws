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

/-! ## Uniform transverse crossing of the actual exit sphere -/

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

def pressure (M δ : ℝ) := δ*(2*departure M)+(followCost M+1)*(2*M)

theorem inner_difference (u v a b : Vec n) :
    |⟪u,a⟫ - ⟪v,b⟫| ≤ ‖u‖*‖a-b‖ + ‖u-v‖*‖b‖ := by
  have he : ⟪u,a⟫ - ⟪v,b⟫ = ⟪u,a-b⟫ + ⟪u-v,b⟫ := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [he,← Real.norm_eq_abs]
  exact (norm_add_le ..).trans (add_le_add (norm_inner_le_norm ..) (norm_inner_le_norm ..))

theorem radial_formula (hi : i ∈ K) (ha : (D i).Admissible γ)
    (ht : t ∈ Icc (D i).u (D i).v) (hs : |σ| = 1) (hu : 0 < z)
    (hr : R.Regular (α₀ t,σ*z)) :
    let b := R.beam (α₀ t,σ*z)
    Shot.radial b ((D i).F t (D i).w₀ b 0) = R.slope (α₀ t,σ*z)*(z*(D i).lam t) := by
  let s := Real.log z / (D i).lam t
  have hl := ha.lam_pos ht
  have he : Real.exp ((D i).lam t*s) = z := by
    rw [show (D i).lam t*s = Real.log z from mul_div_cancel₀ _ hl.ne',Real.exp_log hu]
  have hr' : R.Regular (α₀ t,σ*Real.exp ((D i).lam t*s)) := by rwa [he]
  have hp : 0 < ‖R.lane i t σ s‖ := by
    rw [R.radial_motion hs,he,R.radialTest_eq hs]
    exact mul_pos hu hr.dir_pos
  have hd := Shot.norm_derivative (lane_deriv hi ha ht hr') hp
  have hs' := radialTest_deriv hs (hr'.radial.differentiableAt (by simp))
  have hg := ((hasDerivAt_id' s).const_mul ((D i).lam t)).exp
  have hh := hd.deriv.symm
  rw [show (fun u => ‖R.lane i t σ u‖) = R.radialTest σ (α₀ t) ∘
    (fun u => Real.exp ((D i).lam t*u)) from funext (R.radial_motion hs i t),
    (hs'.comp s hg).deriv] at hh
  simp only [lane,he,mul_one] at hh
  exact hh

namespace Contact
variable (h : R.Contact X i r M δ e χ z σ W Y p x)
include h

theorem frozen_push :
    δ^2/(64*M) ≤ ⟪β₀ x,(V₀ x).2.2⟫ := by
  have hu := h.ray.branch.usable (h.ray.place h.range h.amplitude)
  have hd := h.room.pos
  have hm := h.ray.pos
  have hl := h.ray.side.lam_pos h.range
  have ha := wave_pos (D i) δ e z x
  have hb : δ/8 ≤ ‖β₀ x‖ := by
    linarith only [h.lower,h.ray.beam_lower h.range h.amplitude]
  have hp : 0 < ‖β₀ x‖ := lt_of_lt_of_le (by positivity) hb
  have he := radial_formula h.ray.mem h.ray.side h.range h.ray.sign ha hu
  rw [h.ray.frozen_fast h.range h.amplitude]
  dsimp only at he
  rw [Shot.radial,div_eq_iff hp.ne'] at he
  rw [he]
  have hr : 1/M ≤ (D i).lam x := (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact (h.ray.ramp.base _ h.range).1)
  have h₀ : 0 < R.slope (α₀ x,σ*Ω x) := lt_trans (by norm_num) hu.rising
  have hh := mul_le_mul (mul_le_mul hu.rising.le
    (mul_le_mul h.lower hr (by positivity) ha.le) (by positivity) h₀.le) hb (by positivity) (by positivity)
  convert hh using 1
  ring

theorem outward (hs : pressure M δ * e < δ^2/(64*M)) : Outward Y x := by
  have hh := inner_difference (Y x) (β₀ x) (V₁ x).2.2 (V₀ x).2.2
  have hy : ‖Y x‖ = δ := h.localHit.2.1
  have he := h.ray.fast_error h.room h.range h.amplitude
  have hm := h.ray.pos
  have h₁ := h.ray.step.1
  have h₂ := follow_pos h.ray.field.size
  have ht := hh.trans (add_le_add (mul_le_mul_of_nonneg_left h.speed_error (norm_nonneg _))
    (mul_le_mul he h.speed_bound (norm_nonneg _) (by positivity)))
  rw [hy] at ht
  have hp : 0 < ⟪Y x,(V₁ x).2.2⟫ := by
    unfold pressure at hs
    linarith only [(abs_le.mp ht).1,h.frozen_push,hs]
  have hnorm := h.room.pos.trans_eq hy.symm
  have hv := Shot.norm_derivative (h.ray.actual x h.range).2 hnorm
  unfold Outward
  rw [hv.deriv,Shot.radial_smul]
  exact mul_pos (by positivity) (div_pos hp hnorm)

end Contact
end Plant
end Passage
end ReturnLaws
