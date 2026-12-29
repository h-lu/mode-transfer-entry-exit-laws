module

public import Statement
public import Proofs.SectionSample

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform integrating-factor budget at finite order -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

open Layer

def allowanceRate (H : R.Gauge) (i : Vec q) := -((D i).lam (D i).a - 3*H.μ)

theorem combined_rate (H : R.Gauge) (hi : i ∈ K) :
    (allowanceRate H + (H.rate + H.rate)) i ≤ -(2*H.μ) := by
  simp only [Pi.add_apply,allowanceRate,rate]
  linarith only [H.start hi,H.damping]

theorem rate_radius (hr : H.Narrow r) (hδ : H.Tiny δ) (hx : Stop X r) (j : ℕ) :
    ∃ s > 0, s ≤ H.r ∧ ∀ i ∈ K, ∀ t ≥ 0, ∀ e ∈ Ioo 0 s,
      -allowanceRate H i ≤ poly (F.expansion δ i).α (j+2) (posSample X (D i) e t) e := by
  have hx' := hr.stop hx
  obtain ⟨C,hC,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (close_poly (p := fun i => (F.expansion δ i).α)
      (fun j => (F.expansion_jets hδ hx' j).2) (j+1))).exists
  refine ⟨min H.r (H.μ/C),lt_min H.radius (div_pos H.damping hC),min_le_left ..,?_⟩
  intro i hi t ht e he
  have hl := pos_mem hx ht he.1.le (D i)
  have hu := pos_mem hx' ht he.1.le (D i)
  have he' := lt_min_iff.mp he.2
  have hm := (lt_div_iff₀' hC).mp he'.2
  have hb := hh i hi _ hu e ⟨he.1.le,he'.1⟩
  have hf := F.formalExpansion hi hδ hx'
  rw [Real.norm_eq_abs,(hf.init _ hu).2,(F.germ hi hδ hx').speed_eq _ hu] at hb
  unfold allowanceRate
  linarith only [(abs_le.mp hb).1,hr.2.2 i hi _ hl,hm]

theorem small_correction (hδ : H.Tiny δ) (hx : Stop X H.r) (hs : s ≤ H.r) (j : ℕ) :
    Jet (positiveZone K s) j (H.rate+H.rate) (F.correction δ) := by
  have hh := F.correction_jet hδ (Stop.reflect_jet H.radius hx) j
  refine ⟨fun _ hi _ ht _ he => hh.smooth _ hi _ ht _ (zone_in hs he),?_⟩
  intro k hk τ hτ
  obtain ⟨C,hC,hb⟩ := hh.bound k hk τ hτ
  exact ⟨C,hC,fun _ hi _ ht _ he => hb _ hi _ ht _ (zone_in hs he)⟩

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
