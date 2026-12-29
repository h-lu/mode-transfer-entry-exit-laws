module

public import Statement
public import Proofs.ContactRadius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Rescaling of the full jet remainder, including both endpoints -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {R : ℝ}

theorem scaled_iter (f : ℝ → ℝ) (R : ℝ) (j : ℕ) :
    (iteratedDeriv j (fun x => f (R*x))) = fun x => R^j * iteratedDeriv j f (R*x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    ext x
    rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,pow_succ,mul_assoc]

theorem scaled_mem (hR : 0 < R) (hr : R*L ≤ T) (hz : z ∈ Icc (-L) L) :
    R*z ∈ Icc (-T) T := by
  apply abs_le.mp
  rw [abs_mul,abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hR.le).trans hr

def residue (P : Contact d) (n : ℕ) (δ e z : ℝ) :=
  P.f n δ e (P.radius n δ e*z) / P.radius n δ e^n - P.jetPoly n δ e z

theorem residue_eq (P : Contact d) (hR : 0 < P.radius n δ e) :
    P.residue n δ e =
      fun z => e * P.tail n δ e (P.radius n δ e*z) / P.radius n δ e^n :=
  funext (P.scale_tail hR)

namespace LogData
variable (h : P.LogData n T e M)
include h

theorem residue_cd (hR : 0 < P.radius n δ e) (hz : P.radius n δ e*z ∈ Icc (-T) T) :
    ContDiffAt ℝ n (P.residue n δ e) z := by
  rw [P.residue_eq hR]
  exact (contDiffAt_const.mul ((h.tail_cd δ hz).comp z
    (contDiffAt_const.mul contDiffAt_id))).div_const _

theorem residue_bound (hR : 0 < P.radius n δ e) (hz : P.radius n δ e*z ∈ Icc (-T) T)
    (hj : j ≤ n) : |iteratedDeriv j (P.residue n δ e) z| ≤ e*M*|z|^(n-j) := by
  have he := h.small
  rw [P.residue_eq hR,iteratedDeriv_div_const,iteratedDeriv_const_mul_field,
    scaled_iter,abs_div,abs_mul,abs_mul,abs_of_pos he,abs_of_pos (pow_pos hR _),
    abs_of_pos (pow_pos hR _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.tail_bound δ hj _ hz) (pow_pos hR j).le)
      he.le) (pow_pos hR n).le).trans_eq ?_
  rw [abs_mul,abs_of_pos hR,mul_pow,← pow_sub_mul_pow (P.radius n δ e) hj]
  field_simp

theorem residue_small (hR : 0 < P.radius n δ e) (hz : P.radius n δ e*z ∈ Icc (-T) T) :
    |P.residue n δ e z| ≤ e*M*|z|^n := by
  simpa using h.residue_bound hR hz (Nat.zero_le n)


theorem uniform_residue (hR : 0 < P.radius n δ e) (hr : P.radius n δ e*L ≤ T)
    (hC : M*(max 1 L)^n ≤ C) (hj : j ≤ n) (hz : z ∈ Icc (-L) L) :
    |iteratedDeriv j (P.residue n δ e) z| ≤ C*e := by
  have hM := zero_lt_one.trans_le h.large
  have he := h.small
  refine (h.residue_bound hR (scaled_mem hR hr hz) hj).trans ?_
  rw [mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg z) ((abs_le.mpr hz).trans (le_max_right 1 L)) _).trans
      (pow_le_pow_right₀ (le_max_left 1 L) (Nat.sub_le n j))) hM.le).trans hC) he.le

theorem rescaling (hL : 0 < L) (hr : P.radius n δ e*L ≤ T) (hC : M*(max 1 L)^n ≤ C) :
    P.Rescaling n δ T e L C := by
  intro hR
  have hd (z) (hz : z ∈ Icc (-L) L) :=
    h.residue_cd hR (scaled_mem hR hr hz)
  refine ⟨hr,fun z hz => (hd z hz).contDiffWithinAt,?_⟩
  intro i hi z hz
  change ‖iteratedDerivWithin i (P.residue n δ e) (Icc (-L) L) z‖ ≤ _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (neg_lt_self hL))
    ((hd z hz).of_le (by exact_mod_cast hi)) hz,Real.norm_eq_abs]
  exact h.uniform_residue hR hr hC hi hz

end LogData

theorem Regular.rescaling (h : P.Regular n) (hc : P.Controlled) (hδ : 0 < δ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) (hL : 0 < L) :
    ∃ B > 0, ∀ C ≥ B, Small fun e => P.Rescaling n δ T e L C := by
  obtain ⟨M,hM,hg⟩ := h.log_data hc hT ht
  have hm := zero_lt_one.trans_le hM
  refine ⟨M*(max 1 L)^n,by positivity,?_⟩
  intro C hC
  filter_upwards [hg,h.radius_small hc hδ T M (div_pos hT hL)] with e he hr
  exact he.rescaling hL ((lt_div_iff₀ hL).mp (hr he)).le hC

end Contact
end ReturnLaws

