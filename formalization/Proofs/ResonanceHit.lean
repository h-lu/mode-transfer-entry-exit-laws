module

public import Statement
public import Proofs.MixedFixed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## From a prescribed logarithmic cost to an outward first hit -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

open Plant
variable {α : ℝ}

namespace HitControl
variable (h : P.HitControl γ δ e χ M μ)
include h

theorem after (ht : t ∈ Ico P.b P.v) : t ∈ Icc P.u P.v ∧ 0 ≤ P.S t := by
  have hu : t ∈ Icc P.u P.v := ⟨h.side.ub.le.trans ht.1,ht.2.le⟩
  have hw := h.rate.S_diff (h.side.entry.finish h.side.b_mem).1 (h.side.entry.finish hu).1
  rw [h.side.vanish,sub_zero] at hw
  refine ⟨hu,?_⟩
  rw [hw]
  exact intervalIntegral.integral_nonneg ht.1 fun x hx =>
    (h.side.lam_pos (Icc_subset_Icc h.side.ub.le hu.2 hx)).le

theorem delayed (ht : t ∈ Ico P.b P.v) (hα : 0 ≤ α) (hd : M*(M*e+α) ≤ P.v-t)
    (hn : P.fixedAmp δ χ e ≠ 0) (hz : costReal e (P.fixedAmp δ χ e) = P.S t + α) :
    ∃ x ∈ Ioc P.u P.v, ∃ Y, P.Hits δ e x Y ∧ Outward Y.y x ∧
      |x-t| ≤ reach M δ*e + M*(M*e+α) := by
  have hu := (h.after ht).1
  have hm := h.ramp.pos
  have ha := mt (P.fixed_zero δ χ e).mpr hn
  have hc := h.rate.fixed_cost_at h.side h.ramp.step ha hu
  rw [hz,add_sub_cancel_left] at hc
  have hw := h.ramp.change t hu
  have he : |costReal e (P.amp δ e χ)-P.pivot δ e t| ≤ M*e+α := by
    rw [abs_le] at hw ⊢
    constructor <;> linarith only [hw.1,hw.2,hc,hα]
  obtain ⟨p,hp⟩ := h.ramp.mark h.side.uv.le (z := costReal e (P.amp δ e χ))
    (by
      rw [pivot_start]
      have hs := h.rate.final_diff h.side.entry h.side.u_mem hu
      have hx : 0 ≤ ∫ x in P.u..t, P.lam x := intervalIntegral.integral_nonneg hu.1
        (fun x hx => (h.side.lam_pos (Icc_subset_Icc_right hu.2 hx)).le)
      linarith only [hs,hx,hc,hα])
    (by
      apply le_of_mul_le_mul_left _ hm
      have hs := h.ramp.secant hu h.side.v_mem hu.2
      linarith only [hd,hs,mul_le_mul_of_nonneg_left (abs_le.mp he).2 hm.le])
  obtain ⟨x,hx,Y,hY,ho,hy⟩ := h.contact ha p hp
  have hb := h.ramp.inverse hu hp.1
  rw [hp.2] at hb
  exact ⟨x,hx,Y,hY,ho,(abs_sub_le x p t).trans
    (add_le_add hy (hb.trans (mul_le_mul_of_nonneg_left he hm.le)))⟩

end HitControl

end Passage
end ReturnLaws
