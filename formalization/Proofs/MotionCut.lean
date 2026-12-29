module

public import Statement
public import Proofs.SignedTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact physical incidence and the signed difference of action on the cut -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

def incidentWeight (G : Graded n k 0) (P : Passage n d 1) (X : ℝ → ℝ) (δ : ℝ) (j : ℕ) :=
  P.E X δ j * P.along δ P.u P.a * G.orientationFactor P 0 (P.left onlyCut) (P.right onlyCut)

def chainPrice (k m j : ℕ) (e D : ℝ) := e^j * (chainScale k m e).α^(k-1) * D

theorem Chain.attached (hc : G.Chain m u₀ v₀) (ha : P.Aligned X δ G) (hg : 0 < γ) :
    ∃ U > 0, Small fun e => P.EntrySide γ → EqOn (P.A X δ 0) P.A₀ (Icc P.a P.v) →
      G.Comparison (chainScale k m e) P X δ u₀ v₀ U := by
  obtain ⟨r,hr,h⟩ := ha
  obtain ⟨hh,he⟩ := hc.short.fixed_margin
  obtain ⟨U,hU,hb⟩ := hc.bounded_sections hh
  obtain ⟨hu,hv,hu',hv',_⟩ := hb _ _ he
  refine ⟨U,hU,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with e he hp h₀
  have hl := hp.left onlyCut
  have ht := hp.right onlyCut
  have hz := (h 0 (left_mem_Icc.mpr hr.le)).trans (h₀.mono (Icc_subset_Icc hl.1.1 ht.1.2))
  have hw {x : ℝ} (hx : x ∈ Icc u₀ v₀) (hy : x ∈ P.regularSet) (hn : x ≠ G.c)
      (h₁ : ‖G.column 0 x‖ ≤ U) (h₂ : ‖G.row 0 x‖ ≤ U) : G.Alignment P 0 x U := by
    have hs := hp.spectral hy
    exact align (hz hx) (hs.1.weaken hg.le) hs.2 ((hc.short.cold hx hn).1.physical
      (hc.short.split.self_of_nhds x hx) hc.short.subdim) h₁ h₂
  obtain ⟨h₁,h₂⟩ := hc.short.1.2.2.1
  have huv := h₁.le.trans h₂.le
  exact ⟨rfl,rfl,h e (Ioo_subset_Icc_self he),fun _ hx => congrArg absc (hz hx),
    hw (left_mem_Icc.mpr huv) hl h₁.ne hu' hu,hw (right_mem_Icc.mpr huv) ht h₂.ne' hv' hv⟩

namespace Comparison
variable (h : G.Comparison (chainScale k m e) P X δ (P.left onlyCut) (P.right onlyCut) U)
include h

theorem weight_ne (hb : 0 < β) (ho : P.Order X δ j₀ β) :
    G.incidentWeight P X δ j₀ ≠ 0 := by
  have hu := h.source.inv
  have hv := h.target.inv
  refine mul_ne_zero (mul_ne_zero (abs_pos.mp (hb.trans_le ho.2))
    (P.along_pos _ _ _).ne') (mul_ne_zero ?_ ?_)
  · exact left_ne_zero_of_mul (hv.trans_ne one_ne_zero)
  exact right_ne_zero_of_mul (hu.trans_ne one_ne_zero)

theorem cost_shift (hp : P.EntrySide γ) :
    P.cutShift f = ∫ x in u₀..v₀, f x - G.lam 0 x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hp.cuts onlyCut).2.1.le]
  exact fun _ hx => congrArg (f _ - ·) (h.rate hx).symm

theorem signed_product (hp : P.EntrySide γ) (hv : P.Rate e μ)
    (he : 0 < e) (hf : IntervalIntegrable (G.rate (chainOrder k m) (chainScale k m e)) volume u₀ v₀)
    (j : ℕ) :
    P.K X δ e (P.incidentAt X δ j e) P.u =
      P.retune (G.rate (chainOrder k m) (chainScale k m e)) e
        (chainPrice k m j e (G.incidentWeight P X δ j * G.response m u₀ v₀ e)) := by
  have ht := retune_factor (B := G.A 0 e) hp hv hf (X := X) (δ := δ) h.system
  have ha : 0 < (chainScale k m e).α := Real.rpow_pos_of_pos he _
  have hd := pow_pos ha (k-1)
  rw [Passage.K,product_u,prefactor,single_product,ht,h.source.test h.target,
    retune,retune,chainPrice,incidentWeight,hp.along_u,response,incidentAt]
  unfold Graded.V
  simp only [chainScale]
  field_simp

end Comparison

end Graded
end ReturnLaws
