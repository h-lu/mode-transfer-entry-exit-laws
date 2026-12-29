module

public import Statement
public import Proofs.EntranceVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An integrable O(ε) source after normalization by the exact early action -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable {B N : ℝ}

theorem source_point (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Ioc 0 H.r) (ht : x ∈ (D i).early H.r)
    (hη : 0 < η) (hg : 4*η ≤ H.gap)
    (hs : ((x-(D i).a)/e)*((D i).lam (D i).a-η) ≤ (D i).S x/e)
    (hB : 0 < B) (hC : 0 < C)
    (htail : ∀ t ≥ 0, ‖F.initialTail i δ t‖ ≤ B*Real.exp (((D i).lam (D i).a-H.gap)*t))
    (hchange : ∀ t ≥ 0, ‖F.correction δ i t e - F.correction δ i t 0‖ ≤
      C*e*Real.exp (((D i).lam (D i).a-H.gap)*t)) :
    ‖weighted e (D i).S (F.sourceTail i δ e) x‖ ≤
      (C+H.L*B)*(1+η⁻¹)*e*Real.exp (-η*((x-(D i).a)/e)) := by
  let P := D i
  let s := (x-P.a)/e
  let v := Real.exp ((P.lam P.a-H.gap)*s)
  have hu : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) he.1.le
  have hd : Real.exp (-P.S x/e)*v ≤ Real.exp (-(3*η)*s) := by
    unfold v
    rw [← Real.exp_add,Real.exp_le_exp,neg_div]
    change s*(P.lam P.a-η) ≤ P.S x/e at hs
    linarith only [hs,mul_le_mul_of_nonneg_right hg hu]
  have hl := H.Lpos
  have hv : 0 < v := Real.exp_pos _
  have he' := he.1
  have hh := ContinuousLinearMap.le_of_opNorm_le_of_le _ (F.matrix_change hi hδ hx he ht)
    (htail s hu)
  have h₁ : ‖F.sourceTail i δ e x‖ ≤ (C+H.L*B)*e*(1+s)*v := by
    unfold sourceTail
    apply (norm_add_le _ _).trans
    apply (add_le_add (hchange s hu) hh).trans
    change C*e*v + H.L*(e*(1+s))*(B*v) ≤ _
    linarith only [show 0 ≤ C*e*s*v by positivity]
  have h₂ := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1+s)).trans (time_damp hη hu)
  rw [weighted_norm]
  apply (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans
  change Real.exp (-P.S x/e)*_ ≤ _*Real.exp (-η*s)
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C+H.L*B)*e)]

theorem source_small (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hη : 0 < η) (hg : 4*η ≤ H.gap)
    (hs : ∀ i ∈ K, (D i).Short X l ∧ (D i).Margin l η) :
    ∃ C > 0, ∃ B > 0, ∀ i ∈ K, ∀ e ∈ Ioc 0 (H.r/2), let P := D i
      |P.incident δ| ≤ B ∧
      (∀ x ∈ P.early l, ‖weighted e P.S (F.sourceTail i δ e) x‖ ≤
        C*e*Real.exp (-η*((x-P.a)/e))) ∧
      ‖Real.exp (-P.S (P.a+l)/e) • F.initialTail i δ (l/e)‖ ≤ B*slack (3*η*l) e := by
  obtain ⟨B,hB,hb⟩ := F.tail_bound hδ hx
  obtain ⟨C,hC,hc⟩ := F.correction_change hδ hx
  have hl := H.Lpos
  refine ⟨(C+H.L*B)*(1+η⁻¹),by positivity,B,hB,?_⟩
  intro i hi e he P
  have hk := (hs _ hi).1
  have hm := (hs _ hi).2
  have he' := H.in_right (Ioc_subset_Icc_self he)
  refine ⟨(hb i hi).1,fun x ht => ?_,?_⟩
  · have hw : x ∈ P.early H.r :=
      Icc_subset_Icc_right (add_le_add_right (hk.length hx) _) ht
    refine F.source_point hi hδ hx ⟨he.1,he'.2⟩ hw hη hg ?_ hB hC
      (hb i hi).2 (hc i hi e he)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm _ ht) he.1.le
  have hx' := right_mem_Icc.mpr hk.start_mem.1
  have hd := hm.damp (β := P.lam P.a-H.gap) he.1 hx' (sub_le_sub_left hg _)
  dsimp only at hd
  rw [add_sub_cancel_left] at hd
  have ht := (hb _ hi).2 (l/e) (div_pos hk.pos he.1).le
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hd hB.le).trans_eq
  rw [slack,← neg_mul (3*η) l, mul_div_assoc]

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
