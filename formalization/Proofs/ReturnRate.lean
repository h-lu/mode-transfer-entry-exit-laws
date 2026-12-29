module

public import Statement
public import Proofs.ReturnPrimitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Derivative of the accumulated rate along the physical slow section -/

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

local notation "Λ" => (fun t => R.accumulated σ (α₀ t,Ω t))

theorem linear_change {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × ℝ → G}
    {a v : E} (hg : DifferentiableAt ℝ g (a,z)) :
    fderiv ℝ (fun w : E × ℝ => w.2 • g w) (a,z) (v,c*z) =
      z • fderiv ℝ g (a,z) (v,c*z) + (c*z) • g (a,z) := by
  have hh := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (a,z))).smul hg.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun w : E × ℝ => w.2 • g w) (a,z) = _ from hh]
  rfl

theorem PrimitiveBounds.change (h : R.PrimitiveBounds r M σ)
    {a₀ v : Launch q n d} (hb : R.Region r) (hs : |σ| = 1)
    (hu : (a₀,z) ∈ slab K D r) (hv : ‖v‖ ≤ M) (hc : |c| ≤ M) :
    ‖fderiv ℝ (R.accumulated σ) (a₀,z) (v,c*z)‖ ≤ 2*M^2*z := by
  have hp := h.avg.pos
  have hz : 0 ≤ z := hu.2.1
  have hm : ‖(v,c*z)‖ ≤ M := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_of_nonneg hz]
    exact max_le hv ((mul_le_mul hc (hu.2.2.trans hb.width) hz hp.le).trans_eq (mul_one _))
  have hd := (hb.mean_cd hs hu).differentiableAt (by simp)
  have ht := ((fderiv ℝ (R.meanRate σ) (a₀,z)).le_of_opNorm_le (h.avg.deriv _ hu) (v,c*z)).trans
    (mul_le_mul_of_nonneg_left hm hp.le)
  rw [accumulated_eq,linear_change hd]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hz]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hc hz) (h.avg.size _ hu)
    (norm_nonneg _) (by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left ht hz]

namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

theorem slot (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    (α₀ t,Ω t) ∈ slab K D r := ⟨axis_mem h.mem h.side ht,(wave_pos ..).le,hw⟩

theorem accumulated_rate (hb : R.PrimitiveBounds r M σ)
    (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    ∃ u, ‖u‖ ≤ 2*M^2*Ω t ∧
      HasDerivWithinAt (fun x => e • Λ x) (V₀ t + e • u) (Icc (D i).u (D i).v) t := by
  obtain ⟨v,hv,hv'⟩ := h.geometry.axis t ht
  have hu := h.slot ht hw
  have hc := (h.branch.accumulated_cd h.sign hu).differentiableAt (by simp)
  have hw' := h.ramp.wave_deriv z ht
  unfold pace at hw'
  have hd := Tracking.along h.step.1 hc hv hw'
  refine ⟨_,hb.change h.branch.toRegion h.sign hu hv' (h.ramp.slope _ ht),?_⟩
  apply (hd.const_smul e).congr_deriv
  rw [smul_smul,mul_one_div_cancel h.step.1.ne',one_smul,h.branch.accumulated_deriv h.sign hu,
    density_eq (h.side.lam_pos ht) (by rfl)]
  rfl

theorem rates_cont : ContinuousOn V₁ (Icc (D i).u (D i).v) := by
  have ht : ContinuousOn (fun t => (point D i t e (W t),Y t)) (Icc (D i).u (D i).v) :=
    (((continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)).prodMk
      h.actual.slow_cont).prodMk h.actual.fast_cont)
  exact R.excess_cd.continuous.comp_continuousOn ht

theorem residual (hb : R.PrimitiveBounds r M σ) (hd : Room r M δ e ρ)
    (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    ∃ u, HasDerivWithinAt (fun x => (∫ s in (D i).u..x, V₁ s) - e • Λ x)
      u (Icc (D i).u (D i).v) t ∧ ‖u‖ ≤ (departure M+2*M^2)*(e*Ω t+e^2) := by
  obtain ⟨v,hv,hv'⟩ := h.accumulated_rate hb ht hw
  refine ⟨_,(Volterra.primitive h.rates_cont h.side.u_mem ht).sub hv',?_⟩
  rw [← sub_sub]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg h.step.1.le]
  exact (add_le_add (h.velocities ht hw hd) (mul_le_mul_of_nonneg_left hv h.step.1.le)).trans
    (by linarith only [show 0 ≤ M^2*e^2 from by positivity])

end Ray
end Plant
end Passage
end ReturnLaws
