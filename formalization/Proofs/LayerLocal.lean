module

public import Statement
public import Proofs.LayerPrimitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Local regularity of the parameter integrand with summable higher variations -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ → E} {p : ℝ → E} {s t e : ℝ} {j k : ℕ}


theorem variation_at (h : ContDiffAt ℝ ∞ (Function.uncurry f) (e,t)) (k : ℕ) :
    ContDiffAt ℝ ∞ (Function.uncurry (variation k f)) (e,t) := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × ℝ => fun y => f y z.2))
      ((e,t),e) :=
    h.comp ((e,t),e) (f := fun z => (z.2,z.1.2)) (by fun_prop)
  exact partial_iterated (f := fun z : ℝ × ℝ => fun y => f y z.2)
    (g := Prod.fst) hh contDiffAt_fst k

theorem controlled_at {ι : Type} {S : Zone ι} {a : ι → ℝ} {f : Field ι E} {i : ι}
    (hi : i ∈ S.family) (ha : a i < 0)
    (hc : ∀ e ∈ S.params, ∀ t ≥ 0, ContDiffAt ℝ ∞ (Function.uncurry (timed f i)) (e,t))
    (h : ∀ k, Jet S k a f) : Controlled (timed f i) S.params := by
  refine ⟨S.opened,fun _ he _ ht => (h 0).smooth i hi _ ht _ he,fun j e he t ht => ?_,?_⟩
  · exact ((variation_at (hc e he t ht) j).continuousAt.comp (f := fun t => (e,t))
      (by fun_prop)).continuousWithinAt
  intro j
  have hτ : 0 < -a i/2 := by linarith
  obtain ⟨C,hC,hw⟩ := (h j).bound j le_rfl _ hτ
  refine ⟨-a i/2,hτ,C,hC,fun t ht e he => ?_⟩
  rw [show -(-a i/2) = a i+(-a i/2) by ring]
  exact hw i hi t ht e he

variable {ι : Type} {S : Zone ι} {a : ι → ℝ} {p : Field ι ℝ}

theorem factor_cd {i : ι} (hp : ContDiff ℝ ∞ (Function.uncurry (timed p i))) :
    ContDiff ℝ ∞ (Function.uncurry (timed (factor p) i)) :=
  (primitive_cd hp).neg.exp


theorem controlled_product {i : ι} {l : Field ι (E →L[ℝ] ℝ)} {N : Field ι E}
    {b : ι → ℝ} (hi : i ∈ S.family) (ha : a i + b i < 0)
    (hl : ContDiff ℝ ∞ (Function.uncurry (timed l i)))
    (hp : ∀ i ∈ S.family, ContDiff ℝ ∞ (Function.uncurry (timed p i)))
    (hN : ∀ e ∈ S.params, ∀ t ≥ 0, ContDiffAt ℝ ∞ (Function.uncurry (timed N i)) (e,t))
    (hr : ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params, -a i ≤ p i t e)
    (h₁ : ∀ k, Jet S k 0 l) (h₂ : ∀ k, Jet S k 0 p) (h₃ : ∀ k, Jet S k b N) :
    Controlled (fun e t => factor p i t e * l i t e (N i t e)) S.params := by
  refine controlled_at (f := fun j t e => factor p j t e * l j t e (N j t e))
    (a := a + b) hi ha ?_ ?_
  · intro e he t ht
    exact (factor_cd (hp i hi)).contDiffAt.mul (hl.contDiffAt.clm_apply (hN e he t ht))
  intro k
  have hh := (h₁ k).apply (h₃ k)
  rw [zero_add] at hh
  exact ((h₂ k).factor hp hr).smul hh

end Layer
end ReturnLaws
