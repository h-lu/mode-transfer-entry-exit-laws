module

public import Statement
public import Proofs.PhysicalTest
public import Proofs.PhysicalTransfer
public import Proofs.ReturnRatio

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The same signed coefficient for the exact and substituted physical products -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

open Passage

structure Comparison (G : Graded n g q) (S : Scale q) (P : Passage n d 1)
    (X : ℝ → ℝ) (δ u v M : ℝ) : Prop where
  left : P.left onlyCut = u
  right : P.right onlyCut = v
  system : EqOn (G.A S.ξ S.e) (P.A X δ S.e) (Icc u v)
  rate : EqOn (G.lam S.ξ) P.lam (Icc u v)
  source : G.Alignment P S.ξ u M
  target : G.Alignment P S.ξ v M

def cutCoefficient (G : Graded n g q) (S : Scale q) (P : Passage n d 1)
    (X : ℝ → ℝ) (δ u v : ℝ) (j k : ℕ) :=
  P.incidentAt X δ j S.e * P.along δ P.u P.a *
    G.orientationFactor P S.ξ u v * S.α^(k-1)

theorem single_product (f : Fin 1 → ℝ) : ∏ j, f j = f onlyCut := by
  rw [show (Finset.univ : Finset (Fin 1)) = {onlyCut} by
    ext i; simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]; exact Subsingleton.elim ..,
    Finset.prod_singleton]

variable (h : G.Comparison S P X δ u v M)
include h

theorem Comparison.exact_product (hp : P.EntrySide γ) (hv : P.Rate S.e η)
    (hα : 0 < S.α) (hf : IntervalIntegrable (G.plusRate k R₀ C₀ S) volume u v) (j : ℕ) :
    P.K X δ S.e (P.incidentAt X δ j S.e) P.u =
      P.retune (G.plusRate k R₀ C₀ S) S.e
        (G.cutCoefficient S P X δ u v j k * G.tested k R₀ C₀ S u v) := by
  have he := retune_factor (B := G.A S.ξ S.e) (f := G.plusRate k R₀ C₀ S) hp hv
    (by rwa [h.left,h.right]) (X := X) (δ := δ) (by rw [h.left,h.right]; exact h.system)
  rw [Passage.K,product_u,prefactor,single_product,he,h.left,h.right,
    h.source.test h.target,retune,retune,cutCoefficient,hp.along_u,tested]
  unfold Vplus Graded.V
  have h₁ := pow_pos hα (k-1)
  field_simp

theorem Comparison.approx_product (hp : P.EntrySide γ)
    (hid : G.test S.ξ u v (G.Tstar S.ξ u v) = 1) (k j : ℕ) (R₀ C₀ R CK : ℝ) :
    (P.withCut (G.plusRate k R₀ C₀ S)).substitute X δ j S.e (G.approx k R₀ C₀ R CK S u v) =
      fun t => (G.cutCoefficient S P X δ u v j k *
        (G.B k S u v R * G.central k R₀ C₀ R CK S)) * P.carry δ t := by
  funext t
  change P.product δ (P.incidentAt X δ j S.e)
    (fun _ => P.l (P.right onlyCut) (G.approx k R₀ C₀ R CK S u v (P.r (P.left onlyCut)))) t = _
  rw [product,single_product,h.left,h.right]
  rw [h.source.test h.target,approx,Graded.test,smul_apply,map_smul,smul_eq_mul,
    show G.row S.ξ v (G.Tstar S.ξ u v (G.column S.ξ u)) = 1 from hid,cutCoefficient,hp.along_u]
  ring

end Graded
end ReturnLaws
