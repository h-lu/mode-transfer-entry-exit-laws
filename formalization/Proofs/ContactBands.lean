module

public import Statement
public import Proofs.ContactLocalization

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Length of a whole band of a scaled polynomial -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
open Polynomial

theorem Regular.polynomial (h : P.Regular n) (δ e : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree = n ∧ p.leadingCoeff = P.α n ∧
      ∀ t, p.eval t = P.jetPoly n δ e t := by
  let q : Polynomial ℝ := ∑ j ∈ Finset.range n, monomial j (P.coef n δ e j)
  have hq : q.natDegree ≤ n-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_
    have := Finset.mem_range.mp hi
    omega
  have hd := natDegree_monomial_eq n h.leading
  have hh : q.natDegree < (monomial n (P.α n)).natDegree := by
    rw [hd]
    have := h.order
    omega
  refine ⟨monomial n (P.α n) + q,(natDegree_add_eq_left_of_natDegree_lt hh).trans hd,
    (leadingCoeff_add_of_degree_lt' (degree_lt_degree hh)).trans (leadingCoeff_monomial _ _),?_⟩
  intro t
  rw [P.offset_eq,eval_add,eval_monomial]
  simp only [q,eval_finsetSum,eval_monomial,lower]

theorem Regular.bands (h : P.Regular n) (δ : ℝ) (hL : 0 < L) :
    ∃ B > 0, ∀ C ≥ B, ∀ e > 0, P.Bands n δ e L C := by
  obtain ⟨K,hK,hk⟩ := Cell.band_estimate n
  let A := K*L / |P.α n|
  have ha := abs_pos.mpr h.leading
  have hA : 0 < A := div_pos (mul_pos (zero_lt_one.trans_le hK) hL) ha
  have hn : n ≠ 0 := by have := h.order; omega
  refine ⟨A^(1/(n:ℝ)),by positivity,?_⟩
  intro C hC e he _ a b hab hz
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity))
  rcases hab.eq_or_lt with rfl|hab
  · rw [sub_self]
    positivity
  obtain ⟨p,hp,hl,hf⟩ := h.polynomial δ e
  have h₀ := hk p hp a b hab (L*e) (mul_pos hL he).le
    (fun z ht => by rw [hf]; exact hz z ht)
  rw [hl] at h₀
  have hh : (b-a)^n ≤ A*e := by
    rw [show A*e = K*(L*e) / |P.α n| by unfold A; ring,le_div_iff₀' ha]
    exact h₀
  rw [← Real.mul_rpow hA.le he.le,one_div]
  exact (Real.pow_rpow_inv_natCast (sub_nonneg.mpr hab.le) hn).symm.trans_le
    (Real.rpow_le_rpow (pow_nonneg (sub_nonneg.mpr hab.le) n) hh (by positivity))

end Contact
end ReturnLaws

