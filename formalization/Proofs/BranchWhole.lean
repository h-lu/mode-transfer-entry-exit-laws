module

public import Statement
public import Proofs.BranchQuadrature

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Joining the two centered complex integrals -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem halves {F : ℝ → ℂ} (hk : 3 ≤ k) (hd : Peak d i) (hf : Peak f j)
    (hg : g ≠ 0) (hu : 0 ≤ g.im)
    (hl : ∀ t > 0, F (-t) = shift d g t) (hr : ∀ t > 0, F t = shift f g t) :
    Integrable F ∧ (∫ t, F t) = action d g + action f g := by
  have he₁ : (fun t => F (-t)) =ᵐ[volume.restrict (Ioi (0:ℝ))] shift d g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hl t ht
  have he₂ : F =ᵐ[volume.restrict (Ioi (0:ℝ))] shift f g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hr t ht
  have hi₁ : IntegrableOn (fun t => F (-t)) (Ici (-0)) := by
    rw [neg_zero,integrableOn_Ici_iff_integrableOn_Ioi]
    exact (hd.integrable_of_cont hk (shift_cont (by omega) d hg hu)).congr he₁.symm
  have hi₁' : IntegrableOn F (Iic 0) := by
    simpa only [neg_neg] using (IntegrableOn.comp_neg_Iic (c := (0:ℝ)) hi₁)
  have hi₂ : IntegrableOn F (Ioi 0) :=
    (hf.integrable_of_cont hk (shift_cont (by omega) f hg hu)).congr he₂.symm
  have he := setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi₁' hi₂
  rw [Iic_union_Ioi,Measure.restrict_univ] at he
  refine ⟨by simpa using hi₁'.union hi₂,?_⟩
  rw [he,action,action,← integral_congr_ae he₁,← integral_congr_ae he₂,
    integral_comp_neg_Ioi,neg_zero]

end Branch
end ReturnLaws
