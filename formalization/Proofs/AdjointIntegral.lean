module

public import Statement
public import Proofs.AdjointTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Accumulated residual and the missing half-line tail -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
open Adjoint
variable {T : DualSeries n} {j k : ℕ} {B : ℝ → ℝ → Op n}
namespace RowBounds
variable (h : P.RowBounds X δ l T j e C)

def subtotal (P : Passage n d m) (X : ℝ → ℝ) (δ l : ℝ) (T : DualSeries n) (j : ℕ) (e : ℝ) :=
  ValidIntegral.initial P δ T (j+2) e + ∫ s in (0:ℝ)..l/e, P.integrand X δ T (j+2) e s

def cost (C l M : ℝ) := Real.exp (C*l)*C*M*l

theorem cost_pos (hc : 0 < C) (hl : 0 < l) (hm : 0 < M) : 0 < cost C l M := by
  unfold cost; positivity

include h in
theorem integrated (hl : P.Short X l) (hy : P.EntryIVP X δ e (P.layer X δ e))
    (hc : ContinuousOn P.lam (P.early l)) (hm : 0 < M)
    (hi : ContinuousOn (P.integrand X δ T (j+2) e) (Ici 0))
    (hw : ∀ t ∈ Icc 0 (l/e),
      ‖Real.exp (-P.S (P.a+e*t)/e) • (P.layer X δ e).2 t‖ ≤ M) :
    |test P X δ T j e (l/e) - subtotal P X δ l T j e| ≤ cost C l M * e^(j+1) := by
  let g := fun t => test P X δ T j e t - ∫ s in (0:ℝ)..t, P.integrand X δ T (j+2) e s
  have he := h.small.1
  have ht := div_pos hl.pos he
  have h₀ := left_mem_Icc.mpr ht.le
  have h₁ := right_mem_Icc.mpr ht.le
  have hd (s) (hs : s ∈ Icc 0 (l/e)) :
      HasDerivWithinAt g (source P X δ T j e s) (Icc 0 (l/e)) s := by
    apply ((h.test_deriv hl hy hs).fun_sub
      (Volterra.primitive (hi.mono (fun _ h => h.1)) h₀ hs)).congr_deriv
    ring
  have hv := (convex_Icc 0 (l/e)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := Real.exp (C*l) * (C*e^(j+3)*M))
    (fun s hs => by rw [Real.norm_eq_abs]; exact h.source_bound hc hs (hw _ hs)) h₀ h₁
  simp only [g,intervalIntegral.integral_same,sub_zero,start hy,Real.norm_eq_abs,abs_of_pos ht] at hv
  rw [subtotal,add_comm,← sub_sub]
  apply hv.trans
  have hp := cost_pos h.size hl.pos hm
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one he.le h.small.2 (by omega : j+1 ≤ j+2)) hp.le)
  unfold cost
  exact le_of_eq (by rw [show j+3 = j+2+1 by rfl,pow_succ]; field_simp)

theorem near_full (A : P.ValidIntegral X δ T (j+2)) (hl : 0 < l) :
    Small fun e => ContinuousOn (P.integrand X δ T (j+2) e) (Ici 0) ∧
      |subtotal P X δ l T j e - P.seriesValue X δ T (j+2) e| ≤ e^(j+1) := by
  obtain ⟨d,hd,U,hU,r,hr,hb⟩ := A.bound
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT A.radius,
    ScaleLimit.exponential (mul_pos hd hl) (U/d) (↑(j+1:ℕ))] with e he he' hh
  have hs := Ioo_subset_Icc_self he'
  refine ⟨?_,?_⟩
  · have ht := A.control.cont 0 e (A.inside hs)
    rw [Layer.variation_zero] at ht
    exact ht.congr (A.agrees e hs).symm
  have ht := (div_pos hl he.1).le
  have hu := Layer.cutoff_error ht hd (A.regular.2 e hs)
    (fun t hx => hb _ (Ioo_subset_Icc_self he) _ (ht.trans hx))
  rw [← mul_div_assoc,neg_mul,Real.norm_eq_abs] at hu
  rw [Real.rpow_natCast] at hh
  change |(ValidIntegral.initial P δ T (j+2) e + _) -
    (ValidIntegral.initial P δ T (j+2) e + _)| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact hu.trans hh.le

end RowBounds
end Passage
end ReturnLaws
