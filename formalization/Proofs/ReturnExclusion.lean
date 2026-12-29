module

public import Statement
public import Proofs.ReturnRoom

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## High cost and zero amplitude exclude the entire prescribed interval -/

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
namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

variable {h₀ h₁ : Vec q → ℝ}

include Z in
theorem no_return (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r)
    (hsmall : 4*δ < r)
    (h₀c : ContinuousOn h₀ K) (h₀m : ∀ i ∈ K, (D i).b < h₀ i ∧ h₀ i < (D i).v)
    (h₁c : ContinuousOn h₁ K) (h₁m : ∀ i ∈ K, (D i).u ≤ h₁ i ∧ h₁ i < h₀ i) :
    Small fun e => ∀ i ∈ K, let P := D i
      ↑(P.action e (h₀ i)) < Passage.cost e (P.amp δ e χ) → P.Excludes δ e (h₁ i) := by
  obtain ⟨d₁,hd₁,hm⟩ := compact_positive R.base.compact (h₀c.sub h₁c)
    (fun _ hi => sub_pos.mpr (h₁m _ hi).2)
  obtain ⟨M,hc,hM⟩ := ((F.courses Z hr hx hδ hd ha hχ hb).and (eventually_gt_atTop (0:ℝ))).exists
  have hξ : 0 < d₁/2/M := by positivity
  filter_upwards [hc,room M hδ.1 (hδ.2.1.trans_le H.sub) hsmall,
    ScaleLimit.mul_small (M^2) (half_pos hd₁),slack_small hξ 1 (by have := hδ.1; positivity : 0 < δ/4)]
    with e he he' hu hv i hi P hz
  have h₀i := h₀m i hi
  have h₁i := h₁m i hi
  have h₀' : h₀ i ∈ Icc P.u P.v := ⟨h₁i.1.trans h₁i.2.le,h₀i.2.le⟩
  have h₁' : h₁ i ∈ Icc P.u P.v := ⟨h₁i.1,(h₁i.2.trans h₀i.2).le⟩
  apply (he i hi).exclude hi he' h₁'
  intro hA
  rw [one_mul] at hv
  refine (((he i hi).ray hA).ramp.wave_under h₁' h₀' h₁i.2.le ?_
    (cost_gt_action hz hA).le).trans hv.le
  rw [mul_add,mul_div_cancel₀ _ hM.ne']
  have hdif : d₁ < h₀ i - h₁ i := hm i hi
  linarith only [hdif,hu]

theorem Course.root {Z : R.Forward id} (hc : Course Z X i r M δ e χ)
    (hd : Room r M δ e ρ) (ht : t ∈ Icc (D i).u (D i).v) (hm : M^2*e < (D i).v-t)
    (ha : Passage.cost e ((D i).amp δ e χ) ≤ ↑((D i).action e t)) :
    ∃ p, (D i).Mark δ e (costReal e ((D i).amp δ e χ)) p := by
  obtain ⟨hz,h₀⟩ := cost_le_action ha
  have h := hc.ray hz
  exact h.ramp.mark_from (h.start.trans_lt (by nlinarith [hd.narrow,h.step.1])) ht hm h₀

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
