module

public import Statement
public import Proofs.ContactDecision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Jet expansion with derivative control on the closed coordinate interval -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {f : ℝ → ℝ}

theorem jet_step (h : ContDiffAt ℝ n f x) (hj : j < n) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  rw [iteratedDeriv_succ]
  have hh : ContDiffAt ℝ 1 (iteratedDeriv j f) x := by
    apply cd_iterated
    apply h.of_le
    rw [add_comm]
    exact_mod_cast hj
  exact (hh.differentiableAt one_ne_zero).hasDerivAt

theorem flat_estimate (hM : 0 ≤ M) (hf : ∀ x ∈ Icc (-T) T, ContDiffAt ℝ n f x)
    (hz : ∀ j < n, iteratedDeriv j f 0 = 0)
    (hb : ∀ x ∈ Icc (-T) T, |iteratedDeriv n f x| ≤ M) (hj : j ≤ n) :
    ∀ x ∈ Icc (-T) T, |iteratedDeriv j f x| ≤ M * |x|^(n-j) := by
  induction hj using Nat.decreasingInduction with
  | self => simpa using hb
  | of_succ j hj ih =>
    intro t ht
    have hsub : Icc (-|t|) |t| ⊆ Icc (-T) T :=
      Icc_subset_Icc (neg_le_neg (abs_le.mpr ht)) (abs_le.mpr ht)
    have hbound (x) (hx : x ∈ Icc (-|t|) |t|) :
        ‖iteratedDeriv (j+1) f x‖ ≤ M * |t|^(n-(j+1)) := by
      rw [Real.norm_eq_abs]
      exact (ih _ (hsub hx)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _) hM)
    have hh := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := iteratedDeriv (j+1) f)
      (fun x hx => (jet_step (hf x (hsub hx)) hj).hasDerivWithinAt)
      hbound (show (0:ℝ) ∈ Icc (-|t|) |t| from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
      (show t ∈ Icc (-|t|) |t| from abs_le.mp le_rfl)
    rw [hz j hj,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← pow_succ,
      show n-(j+1)+1 = n-j by omega] at hh
    exact hh

def lower (n : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ i ∈ Finset.range n, c i*t^i

theorem lower_cd (c : ℕ → ℝ) (n : ℕ) (j : ℕ∞ω) (x : ℝ) :
    ContDiffAt ℝ j (lower n c) x := by
  unfold lower
  fun_prop

theorem lower_iter (c : ℕ → ℝ) (n j : ℕ) (x : ℝ) :
    iteratedDeriv j (lower n c) x =
    ∑ i ∈ Finset.range n, c i * ((i.descFactorial j : ℝ) * x^(i-j)) := by
  unfold lower
  rw [iteratedDeriv_fun_sum (f := fun i (y : ℝ) => c i * y^i) (by intros; fun_prop)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [iteratedDeriv_const_mul _ (by fun_prop),iteratedDeriv_pow]


theorem lower_top (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : iteratedDeriv n (lower n c) x = 0 := by
  rw [lower_iter]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]

theorem lower_zero (c : ℕ → ℝ) (hj : j < n) :
    iteratedDeriv j (lower n c) 0 = c j * j.factorial := by
  rw [lower_iter,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [Nat.descFactorial_self]
  intro i _ hij
  rcases lt_or_gt_of_ne hij with h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp [zero_pow (Nat.sub_pos_of_lt h).ne']

def tail (P : Contact d) (n : ℕ) (δ e t : ℝ) :=
  P.H δ e + P.logR n e t - lower n (P.jet n δ e) t

theorem split (P : Contact d) (n : ℕ) (δ e t : ℝ) :
    P.f n δ e t = P.α n*t^n + e*lower n (P.jet n δ e) t + e*P.tail n δ e t := by
  unfold f tail
  ring

namespace LogData
variable (h : P.LogData n T e M)
include h

theorem jet_value (δ : ℝ) (hj : j < n) :
    iteratedDeriv j (lower n (P.jet n δ e)) 0 =
    iteratedDeriv j (fun t => P.H δ e + P.logR n e t) 0 := by
  rw [lower_zero _ hj,jet]
  split_ifs with hn
  · subst j
    simp [h.zero]
  rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hn),div_mul_cancel₀ _ (by positivity)]

theorem tail_cd (δ : ℝ) (ht : t ∈ Icc (-T) T) : ContDiffAt ℝ n (P.tail n δ e) t :=
  (contDiffAt_const.add (h.smooth _ ht)).sub (lower_cd _ _ _ _)

theorem tail_bound (δ : ℝ) (hj : j ≤ n) :
    ∀ t ∈ Icc (-T) T, |iteratedDeriv j (P.tail n δ e) t| ≤ M * |t|^(n-j) := by
  apply flat_estimate (zero_le_one.trans h.large) (fun _ ht => h.tail_cd δ ht) _ _ hj
  · intro k hk
    unfold tail
    rw [iteratedDeriv_fun_sub (contDiffAt_const.add ((h.smooth _ h.center).of_le
      (by exact_mod_cast hk.le))) (lower_cd _ _ _ _),h.jet_value δ hk,sub_self]
  intro x hx
  have hn : 0 < n := by have := h.order; omega
  unfold tail
  rw [iteratedDeriv_fun_sub (contDiffAt_const.add (h.smooth _ hx)) (lower_cd _ _ _ _),
    lower_top,sub_zero,iteratedDeriv_const_add hn]
  exact h.bound _ le_rfl _ hx

theorem tail_small (δ : ℝ) (ht : t ∈ Icc (-T) T) : |P.tail n δ e t| ≤ M*|t|^n := by
  simpa using h.tail_bound δ (Nat.zero_le n) t ht

end LogData
end Contact
end ReturnLaws

