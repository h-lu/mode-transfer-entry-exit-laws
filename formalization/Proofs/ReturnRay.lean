module

public import Statement
public import Proofs.ReturnComparison
public import Proofs.TrackingEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Relative comparison with the moving frozen solution on a terminal ray -/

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

def adjusted (R : Plant K D γ ρ) (i : Vec q) (δ e χ z σ : ℝ) (Y : ℝ → Vec n) (t : ℝ) :=
  Y t - ((D i).reference δ e χ).2 t -
    R.bend (axis D i t,σ*(D i).wave δ e z t)

structure Ray (R : Plant K D γ ρ) (X : ℝ → ℝ) (i : Vec q) (r M δ e χ z σ : ℝ)
    (W : ℝ → Vec d) (Y : ℝ → Vec n) : Prop where
  mem : i ∈ K
  branch : R.Branch r M
  field : R.Bounds M
  geometry : Geometry D i M
  propagate : (D i).Propagation X δ e M
  step : e ∈ Ioc 0 1
  tiny : M*e ≤ 1
  linear : ContinuousOn ((D i).A X δ e) (Icc (D i).u (D i).v)
  tangent : ∀ t ∈ Icc (D i).u (D i).v,
    (D i).A X δ e t = R.tangentAt i t e ((D i).star X δ e)
  change : ∀ t ∈ Icc (D i).u (D i).v, ‖(D i).A X δ e t - (D i).A₀ t‖ ≤ M*e
  actual : R.Segment i e (D i).u (D i).v W Y
  mixed : R.Segment i e (D i).u (D i).v ((D i).reference δ e χ).1 ((D i).reference δ e χ).2
  near : ∀ t ∈ Icc (D i).u (D i).v, let P := D i
    let Z := P.reference δ e χ
    ‖Z.1 t-P.w₀‖ ≤ M*e ∧ ‖Z.1 t-P.star X δ e‖ ≤ e^2 ∧ ‖Z.2 t‖ ≤ e^2
  initial : W (D i).u = ((D i).reference δ e χ).1 (D i).u
  sign : |σ| = 1
  fast : Y (D i).u - ((D i).reference δ e χ).2 (D i).u =
    (D i).wave δ e z (D i).u • σ • (D i).r (D i).u
  start : (D i).wave δ e z (D i).u ≤ e^2

namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

theorem side : (D i).Admissible γ := h.branch.side i h.mem
theorem pos : 0 < M := h.field.pos
theorem ramp : (D i).Ramp δ e M := h.propagate.toRamp
theorem orient (t : ℝ) : |σ * Ω t| = Ω t := by
  rw [abs_mul,h.sign,one_mul,abs_of_pos (wave_pos ..)]

theorem place (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    (α₀ t,σ*Ω t) ∈ window K D r :=
  ⟨axis_mem h.mem h.side ht,abs_le.mp ((h.orient t).trans_le hw)⟩

theorem wave_deriv (ht : t ∈ Icc (D i).u (D i).v) :
    HasDerivWithinAt (fun s => σ * Ω s)
      (σ*Ω t*(((D i).lam t+e*(D i).transport δ t)/e)) (Icc (D i).u (D i).v) t := by
  apply ((h.ramp.wave_deriv z ht).const_mul σ).congr_deriv
  rw [mul_assoc]
  rfl

theorem compare (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (hB : 1 ≤ B) (hb : e*B ≤ 1)
    (hy : ‖R.adjusted i δ e χ z σ Y t - Ω t • σ • (D i).r t‖ ≤ e*B*Ω t)
    (hs : ‖W t - (Z₀).1 t‖ ≤ e*B*Ω t) :
    R.Comparison i r M e t (Ω t) (σ*Ω t) B (W t) ((Z₀).1 t) ((D i).star X δ e) (Y t) ((Z₀).2 t) := by
  obtain ⟨hu,hv,hr⟩ := h.near t ht
  refine ⟨h.branch,h.field,h.place ht hw,h.orient _,h.step,h.tiny,hB,hb,hu,hv,hr,hs,?_,?_⟩
  · rw [beam_eq,← sub_sub,sub_right_comm,show (α₀ t).2.2 = (D i).r t by rfl,mul_comm σ,← smul_smul,mul_comm (Ω t) σ]
    exact hy
  have hl := h.change t ht
  rw [h.tangent t ht,R.base_eq h.mem (h.side.entry.finish ht).1] at hl
  exact hl

theorem bend_derivative (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    let a := α₀ t
    let u := σ * Ω t
    ∃ f, ‖f‖ ≤ 3*M^2*u^2 ∧
      HasDerivWithinAt (fun x => R.bend (α₀ x,σ*Ω x))
        ((1/e) • (R.quick i t 0 (D i).w₀ (R.beam (a,u)) -
          R.tangentAt i t 0 (D i).w₀ (u • (D i).r t) + e • f)) (Icc (D i).u (D i).v) t := by
  have hu := h.place ht hw
  have hr := h.branch.usable hu
  obtain ⟨v,hv,hb⟩ := h.geometry.axis t ht
  have hd := Tracking.along h.step.1 ((bend_cd hr).differentiableAt (by simp)) hv
    (h.wave_deriv ht)
  have he := R.excess_actual h.mem (h.side.entry.finish ht).1 (left_mem_Icc.mpr R.radius.le)
    (mem_closedBall_self R.radius.le) (mem_closedBall_zero_iff.mpr hr.small.le)
  have hf := congrArg (fun y => y.2.2) he
  refine ⟨_,h.branch.bend_error hu hb (h.ramp.slope t ht),?_⟩
  apply hd.congr_deriv
  rw [bend_velocity h.mem h.side ht hr,R.base_eq h.mem (h.side.entry.finish ht).1]
  rw [show R.quick i t 0 (D i).w₀ (R.beam (α₀ t,σ*Ω t)) =
    (D i).F t (D i).w₀ (R.beam (α₀ t,σ*Ω t)) 0 from hf]
  rfl

theorem driven (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (hB : 1 ≤ B) (hb : e*B ≤ 1)
    (hy : ‖R.adjusted i δ e χ z σ Y t - Ω t • σ • (D i).r t‖ ≤ e*B*Ω t)
    (hs : ‖W t - (Z₀).1 t‖ ≤ e*B*Ω t) :
    let f := R.adjusted i δ e χ z σ Y
    ∃ v u, HasDerivWithinAt f ((1/e) • ((D i).A X δ e t (f t) + v)) (Icc (D i).u (D i).v) t ∧
      HasDerivWithinAt (W - (Z₀).1) u (Icc (D i).u (D i).v) t ∧
      ‖v‖ ≤ charge M*Ω t*(e^2+e*B*Ω t) ∧ ‖u‖ ≤ 4*M*Ω t := by
  have hc := h.compare ht hw hB hb hy hs
  obtain ⟨u,hu,hd⟩ := h.bend_derivative ht hw
  have hh := hc.error_budget hu
  have ha := h.actual t ht
  have hm := h.mixed t ht
  refine ⟨_,_,?_,(ha.1.sub hm.1).hasDerivWithinAt,hh,hc.slow_rate⟩
  apply (((ha.2.sub hm.2).hasDerivWithinAt).sub hd).congr_deriv
  rw [h.tangent t ht,adjusted,add_sub_cancel,← smul_sub,← smul_sub]
  rfl

end Ray
end Plant
end Passage
end ReturnLaws
