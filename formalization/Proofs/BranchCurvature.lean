module

public import Statement
public import Proofs.BranchGap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Multiplicity at and above the minimum of the top gap -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

namespace Valley
variable (hv : Valley d i c)
include hv

theorem apart (j : Fin k) : c-d j ≠ 0 := by
  rcases eq_or_ne j i with rfl|h
  · exact (sub_neg.mpr hv.upper).ne
  exact (sub_pos.mpr (hv.lower j h)).ne'

theorem slope_right (hx : c < x) (hx' : x < d i) : slope d x ≠ 0 := by
  have ht := gap_neg hx' (fun j hj => (hv.lower j hj).trans hx)
  have hh : balance d x < balance d c := by
    apply Finset.sum_lt_sum_of_nonempty ⟨i,Finset.mem_univ _⟩
    intro j _
    rcases eq_or_ne j i with rfl|hj
    · rw [← neg_sub (d j) x,← neg_sub (d j) c,inv_neg,inv_neg,neg_lt_neg_iff]
      exact (inv_lt_inv₀ (sub_pos.mpr hv.upper) (sub_pos.mpr hx')).mpr (sub_lt_sub_left hx _)
    exact (inv_lt_inv₀ (sub_pos.mpr ((hv.lower j hj).trans hx))
      (sub_pos.mpr (hv.lower j hj))).mpr (sub_lt_sub_right hx _)
  rw [hv.zero] at hh
  rw [slope_real ht.ne]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hh.ne ht.ne)

theorem curvature : (base d).derivative.derivative.eval (c:ℂ) ≠ 0 := by
  have hn := (real_value d c).trans_ne (Complex.ofReal_ne_zero.mpr hv.neg.ne)
  have he : ∀ᶠ z in 𝓝 (c:ℂ), product d z ≠ 0 :=
    (strict d _).hasDerivAt.continuousAt.eventually (eventually_ne_nhds hn)
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (j : Fin k) (z : ℂ) => (z-d j)⁻¹)
    (A' := fun j => (-1:ℂ)/((c:ℂ)-d j)^2) (x := (c:ℂ))
    (fun j _ => ((hasDerivAt_id' _).sub_const _).inv (factor_ne hn j))
  have hd : HasDerivAt (slope d) _ (c:ℂ) :=
    (hs.mul (strict d _).hasDerivAt).congr_of_eventuallyEq (he.mono fun _ h => sum_formula h)
  have hq := ((base d).derivative.hasDerivAt (c:ℂ)).unique hd
  rw [hq,hv.critical,mul_zero,add_zero]
  apply mul_ne_zero _ hn
  have hr : (∑ j, (-1:ℝ)/(c-d j)^2) < 0 := by
    exact Finset.sum_neg (fun j _ => div_neg_of_neg_of_pos (by norm_num)
      (sq_pos_of_ne_zero (hv.apart j))) ⟨i,Finset.mem_univ _⟩
  have hu := Complex.ofReal_ne_zero.mpr hr.ne
  push_cast at hu
  exact hu

theorem scale (ht : 0 < t) : Valley (fun j => t*d j) i (t*c) := by
  refine ⟨fun j hj => mul_lt_mul_of_pos_left (hv.lower j hj) ht,
    mul_lt_mul_of_pos_left hv.upper ht,?_,?_⟩
  · simp only [balance,← mul_sub,mul_inv,← Finset.mul_sum]
    exact (show t⁻¹ * balance d c = 0 by rw [hv.zero,mul_zero])
  · intro x hx hx'
    have hh := hv.least (x/t) ((le_div_iff₀' ht).mpr hx) ((div_le_iff₀' ht).mpr hx')
    have he (u : ℝ) : value (fun j => t*d j) (t*u) = t^k * value d u := by
      simp only [value,← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
    have hq := mul_le_mul_of_nonneg_left hh (pow_pos ht k).le
    rwa [← he,← he,mul_div_cancel₀ _ ht.ne'] at hq

end Valley

end Branch
end ReturnLaws
