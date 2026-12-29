module

public import Statement
public import Proofs.ContactTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Attainment and decay of the maximum lower-jet scale -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

def rootScale (P : Contact d) (n : ℕ) (δ e : ℝ) (j : ℕ) :=
  (e*|P.jet n δ e j|) ^ (1 / ((n-j : ℕ) : ℝ))

theorem radius_max (P : Contact d) (hn : 0 < n) (δ e : ℝ) :
    (∃ j < n, P.radius n δ e = P.rootScale n δ e j) ∧
      ∀ j < n, P.rootScale n δ e j ≤ P.radius n δ e := by
  let A := P.rootScale n δ e '' Iio n
  have hA : A.Nonempty := ⟨_,0,hn,rfl⟩
  have ha : P.radius n δ e = sSup A := by
    unfold radius
    congr 1
    ext t
    simp only [A,mem_image,mem_Iio,mem_ofPred_eq,rootScale]
    simp_rw [eq_comm (a := t)]
  obtain ⟨x,hx⟩ := ((finite_Iio n).image (P.rootScale n δ e)).isCompact.exists_isGreatest hA
  rw [ha,hx.csSup_eq]
  obtain ⟨j,hj,hj'⟩ := hx.1
  exact ⟨⟨j,hj,hj'.symm⟩,fun k hk => hx.2 ⟨k,hk,rfl⟩⟩

theorem rootScale_pow (P : Contact d) (δ : ℝ) (hj : j < n) (he : 0 < e) :
    (P.rootScale n δ e j)^(n-j) = e*|P.jet n δ e j| := by
  rw [rootScale,one_div,Real.rpow_inv_natCast_pow (by positivity) (by omega)]

theorem radius_nonneg (P : Contact d) (δ : ℝ) (hn : 0 < n) (he : 0 < e) :
    0 ≤ P.radius n δ e :=
  (Real.rpow_nonneg (mul_nonneg he.le (abs_nonneg _)) _).trans
    ((P.radius_max hn δ e).2 0 hn)

theorem jet_le (P : Contact d) (δ : ℝ) (he : 0 < e) (hj : j < n) :
    e*|P.jet n δ e j| ≤ (P.radius n δ e)^(n-j) := by
  rw [← P.rootScale_pow δ hj he]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _)
    ((P.radius_max (by omega) δ e).2 j hj) _

def coef (P : Contact d) (n : ℕ) (δ e : ℝ) (j : ℕ) :=
  e * P.jet n δ e j / (P.radius n δ e)^(n-j)

theorem coef_le (P : Contact d) (he : 0 < e) (hR : 0 < P.radius n δ e) (hj : j < n) :
    |P.coef n δ e j| ≤ 1 := by
  rw [coef,abs_div,abs_of_pos (pow_pos hR _),abs_mul,abs_of_pos he,
    div_le_one (pow_pos hR _)]
  exact P.jet_le _ he hj


theorem LogData.jet_bound (h : P.LogData n T e M) (δ : ℝ) (hj : j < n) :
    e*|P.jet n δ e j| ≤ |e*P.H δ e| + e*M := by
  rw [jet]
  have he := h.small
  have hM := zero_lt_one.trans_le h.large
  split_ifs
  · rw [abs_mul,abs_of_pos he]
    exact le_add_of_nonneg_right (mul_pos he hM).le
  rw [abs_div,abs_of_pos (show (0:ℝ) < j.factorial by positivity)]
  refine le_add_of_nonneg_of_le (abs_nonneg _) (mul_le_mul_of_nonneg_left
    ((div_le_self (abs_nonneg _) ?_).trans (h.bound _ hj.le _ h.center)) he.le)
  exact Nat.one_le_cast.mpr (Nat.factorial_pos _)

theorem Regular.radius_small (h : P.Regular n) (hc : P.Controlled) (hδ : 0 < δ)
    (T M : ℝ) (htol : 0 < tol) :
    Small fun e => P.LogData n T e M → P.radius n δ e < tol := by
  have hu := lt_min zero_lt_one htol
  filter_upwards [(h.flat hc hδ M).eventually_lt_const (pow_pos hu n)] with e he
  intro hg
  obtain ⟨k,hk,hk'⟩ := (P.radius_max (n := n) (by have := h.order; omega) δ e).1
  apply lt_of_pow_lt_pow_left₀ (n-k) htol.le
  rw [hk',P.rootScale_pow δ hk hg.small]
  exact (hg.jet_bound δ hk).trans_lt (he.trans_le
    ((pow_le_pow_of_le_one hu.le (min_le_left _ _) (Nat.sub_le n k)).trans
      (pow_le_pow_left₀ hu.le (min_le_right _ _) _)))

theorem offset_eq (P : Contact d) (n : ℕ) (δ e z : ℝ) :
    P.jetPoly n δ e z = P.α n*z^n + lower n (P.coef n δ e) z := rfl

theorem scaled_lower (P : Contact d) (hR : 0 < P.radius n δ e) (z : ℝ) :
    e * lower n (P.jet n δ e) (P.radius n δ e*z) / P.radius n δ e ^ n =
      lower n (P.coef n δ e) z := by
  rw [lower,lower,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := (Finset.mem_range.mp hi).le
  rw [coef,mul_pow,← pow_sub_mul_pow (P.radius n δ e) hh]
  field_simp

theorem scale_tail (P : Contact d) (hR : 0 < P.radius n δ e) (z : ℝ) :
    P.f n δ e (P.radius n δ e*z) / P.radius n δ e ^ n - P.jetPoly n δ e z =
      e * P.tail n δ e (P.radius n δ e*z) / P.radius n δ e ^ n := by
  rw [P.split,add_div,add_div,P.scaled_lower hR,P.offset_eq,mul_pow]
  field_simp
  ring

end Contact
end ReturnLaws

