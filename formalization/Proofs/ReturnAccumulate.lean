module

public import Statement
public import Proofs.ReturnRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Integration of the weighted remainder without a logarithmic loss -/

set_option synthInstance.maxHeartbeats 180000

namespace Tracking
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M e C U : ℝ} {p : ℝ → ℝ} {f : ℝ → E}

theorem Growth.accumulate (h : Growth a b e M p) (hab : a ≤ b) (hC : 0 ≤ C)
    (ha : ‖f a‖ ≤ U*e^2)
    (hd : ∀ t ∈ Icc a b, ∃ u, HasDerivWithinAt f u (Icc a b) t ∧
      ‖u‖ ≤ C * (e*p t + e^2)) :
    ‖f b‖ ≤ (U+C*(M+M))*e^2 := by
  let g (t : ℝ) := U*e^2 + C*e^2*(M*p t+(t-a))
  have he := h.step
  have hm := h.pos
  have h₁ := h.value _ (left_mem_Icc.mpr hab)
  have h₂ := h.value _ (right_mem_Icc.mpr hab)
  have h₀ : ‖f a‖ ≤ g a := by
    unfold g
    rw [sub_self,add_zero]
    exact ha.trans (le_add_of_nonneg_right (by have := h₁.1; positivity))
  have hg : g b ≤ (U+C*(M+M))*e^2 := by
    have ht := add_le_add (mul_le_of_le_one_right hm.le h₂.2) h.width
    exact (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*e^2))
      (U*e^2)).trans_eq (by ring)
  apply le_trans _ hg
  apply compare hab h₀
  intro t ht
  obtain ⟨u,hu,hu'⟩ := hd _ ht
  obtain ⟨v,hv,hv'⟩ := h.rises _ ht
  have hh := (((hv.const_mul M).add ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt).const_mul
    (C*e^2)).const_add (U*e^2)
  have hcmp := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ C*e)
  exact ⟨u,_,hu,hh,hu'.trans (by linarith only [hcmp])⟩

end Tracking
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

def rateCost (M : ℝ) := M + (departure M+2*M^2)*(M+M)

namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

theorem accumulate (hp : R.PrimitiveBounds r M σ) (hd : Room r M δ e ρ)
    (hx : x ∈ Icc (D i).u (D i).v) (hw : Ω x ≤ r) :
    ‖(∫ s in (D i).u..x, V₁ s) - e • Λ x‖ ≤ rateCost M*e^2 := by
  have hg := h.ramp.growth hx (hw.trans h.branch.width) le_rfl
  have hm := h.pos
  have he := h.step.1
  have hc := departure_pos h.field.size
  let f := fun t => (∫ s in (D i).u..t, V₁ s) - e • Λ t
  apply hg.accumulate (f := f) hx.1 (show 0 ≤ departure M+2*M^2 by positivity)
  · have ha := h.slot h.side.u_mem (h.below hx hw (left_mem_Icc.mpr hx.1))
    have ho := wave_pos (D i) δ e z (D i).u
    unfold f
    dsimp only
    rw [intervalIntegral.integral_same,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg he.le,
      accumulated_eq,norm_smul,Real.norm_of_nonneg ho.le]
    apply (mul_le_of_le_one_left (by positivity) h.step.2).trans
    rw [mul_comm M]
    exact mul_le_mul h.start (hp.avg.size _ ha) (norm_nonneg _) (sq_nonneg _)
  intro t ht
  obtain ⟨u,hu,hv⟩ := h.residual hp hd (domain hx ht) (h.below hx hw ht)
  exact ⟨u,hu.mono (domain hx),hv⟩

end Ray
end Plant
end Passage
end ReturnLaws
