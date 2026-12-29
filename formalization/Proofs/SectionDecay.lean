module

public import Statement
public import Proofs.SectionRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One exponential majorant for every coefficient integral in the family -/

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

def Represents (F : H.Walk (Stop.reflect X H.r)) (δ : ℝ) (k : ℕ) (s : ℝ)
    (f : Layer.Field (Vec q) ℝ) :=
  Decaying (positiveZone K s) (allowanceRate H + (H.rate+H.rate)) f H.μ ∧
    ∀ i ∈ K, ∀ e ∈ Ioo 0 s, EqOn (timed f i e)
      ((D i).integrand X δ (F.expansion δ i) k e) (Ici 0)

theorem integrand_decay (hr : H.Narrow r) (hδ : H.Tiny δ) (hx : Stop X r) (j : ℕ) :
    ∃ s > 0, s ≤ H.r ∧ ∃ f, F.Represents δ (j+2) s f := by
  obtain ⟨s,hs,hs',hp⟩ := F.rate_radius hr hδ hx j
  have hx' := hr.stop hx
  have hJ := F.expansion_jets hδ hx'
  have hf := fun i (hi : i ∈ K) => F.formalExpansion hi hδ hx'
  obtain ⟨l,hl,hl',hl₀⟩ := F.sampled (p := fun i => (F.expansion δ i).row) hx' hs'
    (fun k => (hJ k).1) (fun i hi => (hf i hi).rows) (j+2)
  obtain ⟨p,hp₁,hp₂,hp₀⟩ := F.sampled (p := fun i => (F.expansion δ i).α) hx' hs'
    (fun k => (hJ k).2) (fun i hi => (hf i hi).rates) (j+2)
  let f : Layer.Field (Vec q) ℝ := fun i t e =>
    Layer.factor p i t e * l i t e (F.correction δ i t e)
  have hc (i) (hi : i ∈ K) (e) (he : e ∈ Ioo 0 s) (t : ℝ) :
      ContDiffAt ℝ ∞ (Function.uncurry (timed f i)) (e,t) :=
    (factor_cd (hp₂ i hi)).contDiffAt.mul ((hl' i hi).contDiffAt.clm_apply
      (F.correction_cd hi hδ hx' (zone_in hs' he) t))
  refine ⟨s,hs,hs',f,⟨H.damping,fun _ hi => combined_rate H hi,?_,?_⟩,?_⟩
  · intro i hi k e he t _
    exact ((variation_at (hc i hi e he t) k).continuousAt.comp (f := fun t => (e,t))
      (by fun_prop)).continuousWithinAt
  · intro k
    have hz := (hl k).apply (F.small_correction hδ hx' hs' k)
    rw [zero_add] at hz
    have hh := (hp₁ k).factor (a := allowanceRate H) hp₂ (fun i hi t ht e he =>
      (hp i hi t ht e he).trans_eq (hp₀ i hi t ht e he).symm)
    exact hh.smul hz
  intro i hi e he t ht
  change Layer.factor p i t e * l i t e (F.correction δ i t e) = _
  rw [F.correction_eq_remainder hi hδ hx' ⟨he.1.le,he.2.le.trans hs'⟩ ht,hl₀ i hi t ht e he]
  unfold integrand Layer.factor Layer.integrate primitive
  congr 3
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun z hz => hp₀ i hi z hz.1 e he

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
