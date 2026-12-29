module

public import Statement
public import Proofs.PhysicalProduct
public import Proofs.PhysicalBounds
public import Proofs.GradeBounded

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Attaching the current full equation and unperturbed rate on the closed cut -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}

open Passage

theorem Short.fixed_margin (hs : G.Short k u v) :
    0 < G.margin u v ∧ G.Ends u v (G.margin u v) u v := by
  obtain ⟨hu,hv⟩ := hs.1.2.2.1
  exact ⟨lt_min (sub_pos.mpr hu) (sub_pos.mpr hv),⟨le_rfl,
    le_sub_comm.mpr (min_le_left ..)⟩,⟨add_le_of_le_sub_left (min_le_right ..),le_rfl⟩⟩

theorem Corridor.comparison (hc : G.Corridor k u v (G.margin u v) R₀ C₀ N C S)
    (hs : G.Short k u v) (ha : P.EntrySide γ) (hγ : 0 < γ)
    (hb : EqOn (P.A X δ 0) P.A₀ (Icc P.a P.v))
    (hl : P.left onlyCut = u) (hr : P.right onlyCut = v)
    (h₀ : EqOn (G.A S.ξ 0) (P.A X δ 0) (Icc u v))
    (he : EqOn (G.A S.ξ S.e) (P.A X δ S.e) (Icc u v)) :
    G.Comparison S P X δ u v N := by
  have hu := ha.left onlyCut
  have hv := ha.right onlyCut
  rw [hl] at hu
  rw [hr] at hv
  have hw : u ≤ v := by rw [← hl,← hr]; exact (ha.cuts onlyCut).2.1.le
  have ht : EqOn (G.A S.ξ 0) P.A₀ (Icc u v) := h₀.trans (hb.mono (Icc_subset_Icc hu.1.1 hv.1.2))
  obtain ⟨h₁,h₂⟩ := hc.sections _ _ hs.fixed_margin.2
  have hv' {t : ℝ} (hx : t ∈ Icc u v) (hy : t ∈ P.regularSet)
      (hz : G.Endpoint k u v N S t) : G.Alignment P S.ξ t N := by
    have hp := ha.spectral hy
    exact align (ht hx) (hp.1.weaken hγ.le) hp.2 (hz.valid.physical hz.split hc.dim) hz.col hz.row
  exact ⟨hl,hr,he,fun x hx => congrArg absc (ht hx),hv' (left_mem_Icc.mpr hw) hu h₁,
    hv' (right_mem_Icc.mpr hw) hv h₂⟩

theorem Comparison.shift (h : G.Comparison S P X δ u v M)
    (hg : Growth (G.plusRate k R₀ C₀ S) (G.lam S.ξ) u v S.α (G.change k S) C tol)
    (hp : P.EntrySide γ) :
    IntervalIntegrable (G.plusRate k R₀ C₀ S) volume (P.left onlyCut) (P.right onlyCut) ∧
    |P.cutShift (G.plusRate k R₀ C₀ S) - S.α^2*G.change k S| ≤ tol*S.α^2 := by
  have hu := (hp.cuts onlyCut).2.1.le
  rw [h.left,h.right] at hu
  rw [cutShift,h.left,h.right]
  have ht : (∫ x in u..v, G.plusRate k R₀ C₀ S x - P.lam x) =
      ∫ x in u..v, G.plusRate k R₀ C₀ S x - G.lam S.ξ x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    exact fun x hx => congrArg (G.plusRate k R₀ C₀ S x - ·) (h.rate hx).symm
  rw [ht]
  exact ⟨hg.1,hg.2.1⟩

end Graded
end ReturnLaws
