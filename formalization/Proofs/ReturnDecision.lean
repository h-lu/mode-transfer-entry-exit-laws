module

public import Statement
public import Proofs.ReturnTrial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The exact signed nonlinear return test, uniformly in the compact family -/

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
namespace Trial
variable {Z : R.Forward id} (h : Trial Z X i r M δ e χ)
include h

theorem decision (ht : t ∈ Icc (D i).u (D i).v) (hm : M^2*e < (D i).v-t)
    (hc : accuracyCost M δ 0 ≤ C) : (D i).Decision δ e χ t C := by
  refine ⟨h.entry.2.1,h.entry.2.2.1,h.entry.2.2.2.1,fun ha => ?_,h.zero⟩
  obtain ⟨p,hp⟩ := h.toCourse.root h.room ht hm ha
  have hn := (cost_le_action ha).1
  rw [sq]
  exact h.law hn hp hn hp rfl trivial le_rfl (by simp) (by simp) hc

end Trial

variable {h₀ : Vec q → ℝ}

include Z in
theorem decisions (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hb : R.Region r)
    (hsmall : 4*δ < r)
    (h₀c : ContinuousOn h₀ K) (h₀m : ∀ i ∈ K, (D i).b < h₀ i ∧ h₀ i < (D i).v) :
    ∀ᶠ C in atTop, Small fun e => ∀ i ∈ K, (D i).Decision δ e χ (h₀ i) C := by
  obtain ⟨M,hM⟩ := (F.trials Z hr hx hδ hd ha hχ hb hsmall).exists
  obtain ⟨μ,hμ,hm⟩ := compact_positive R.base.compact (R.base.v.sub h₀c)
    (fun _ hi => sub_pos.mpr (h₀m _ hi).2)
  filter_upwards [eventually_ge_atTop (accuracyCost M δ 0)] with C hc
  filter_upwards [hM,ScaleLimit.mul_small (M^2) hμ] with e he hε i hi
  have ht := h₀m i hi
  exact (he _ hi).decision ⟨((ha _ hi).ub.trans ht.1).le,ht.2.le⟩ (hε.trans (hm _ hi)) hc

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
