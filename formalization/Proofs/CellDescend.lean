module

public import Statement
public import Proofs.CellIncrement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Polynomial descent from the top derivative -/

namespace Cell
variable {n j k : ℕ} {T a b l r t u x y z e C α : ℝ} {f g : ℝ → ℝ}
open Polynomial
variable {p q : Polynomial ℝ} {η K : ℝ}

theorem primitive_deriv (p : Polynomial ℝ) : derivative (primitive p) = p := by
  rw [primitive,derivative_sum]
  refine Eq.trans ?_ p.as_sum_range.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_monomial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    div_mul_cancel₀ _ (by positivity)]

theorem primitive_degree (p : Polynomial ℝ) : (primitive p).natDegree ≤ p.natDegree + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hi)

theorem primitive_diff (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y => (primitive p).eval y) (p.eval x) x := by
  simpa only [primitive_deriv] using (primitive p).hasDerivAt x

theorem descend_deriv (n k : ℕ) (α l r : ℝ) (f : ℝ → ℝ) :
    derivative (descend n α l r f (k+1)) = descend n α l r f k := by
  simp only [descend,derivative_add,derivative_C,add_zero,primitive_deriv]

theorem descend_anchor (n k : ℕ) (α l r : ℝ) (f : ℝ → ℝ) :
    (descend n α l r f (k+1)).eval (anchor f (n-(k+1)) l r) =
      iteratedDeriv (n-(k+1)) f (anchor f (n-(k+1)) l r) := by
  simp [descend]

theorem descend_degree (n k : ℕ) (α l r : ℝ) (f : ℝ → ℝ) :
    (descend n α l r f k).natDegree ≤ k := by
  induction k with
  | zero => simp only [descend,natDegree_C,le_refl]
  | succ k ih =>
    rw [descend]
    exact (natDegree_add_le _ _).trans (max_le
      ((primitive_degree _).trans (Nat.succ_le_succ ih)) (by simp))

structure Data (n : ℕ) (α T η : ℝ) (f : ℝ → ℝ) : Prop where
  order : 2 ≤ n
  diff : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ n f t
  nonzero : ∀ t ∈ Icc (-T) T, iteratedDeriv n f t ≠ 0
  err : Relative (iteratedDeriv n f) (fun _ => n.factorial * α) (-T) T η
  small : 0 ≤ η ∧ η < 1

namespace Data
variable (h : Data n α T η f)
include h

theorem continuous (hj : j ≤ n) : ContinuousOn (iteratedDeriv j f) (Icc (-T) T) :=
  fun _ ht => (cd_iterated (m := 0) ((h.diff _ ht).of_le (by simpa using hj))).continuousAt.continuousWithinAt

theorem step (hj : j < n) (hx : x ∈ Icc (-T) T) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  rw [iteratedDeriv_succ]
  have hh : ContDiffAt ℝ 1 (iteratedDeriv j f) x := by
    apply cd_iterated
    apply (h.diff x hx).of_le
    rw [add_comm]
    exact_mod_cast hj
  exact (hh.differentiableAt one_ne_zero).hasDerivAt

variable (ha : Adjacent n T f l r)
include ha

theorem signed (hj : 1 ≤ j) (hj' : j ≤ n) : FixedSign (iteratedDeriv j f) l r := by
  have hs := Icc_subset_Icc ha.2.1.1.1 ha.2.2.1.1.2
  refine ⟨(h.continuous hj').mono hs,?_⟩
  intro t ht
  have h₀ := hs (Ioo_subset_Icc_self ht)
  rcases hj'.eq_or_lt with rfl|hle
  · exact h.nonzero t h₀
  · exact fun hz => ha.2.2.2 t ht ⟨h₀,.inr (.inr ⟨j,⟨hj,hle⟩,hz⟩)⟩

theorem decrease (hk : k < n) :
    Relative (iteratedDeriv (n-k) f) (fun x => (descend n α l r f k).eval x) l r η := by
  have hs := Icc_subset_Icc ha.2.1.1.1 ha.2.2.1.1.2
  induction k with
  | zero =>
    intro t ht
    simpa [descend] using h.err t (hs ht)
  | succ k ih =>
    let j := n-(k+1)
    have hj : j < n := by unfold j; omega
    have h₁ := h.signed ha (j := j) (by unfold j; omega) hj.le
    have h₂ := h.signed ha (j := n-k) (by omega) (by omega)
    have hd (x) (hx : x ∈ Ioo l r) :
        HasDerivAt (iteratedDeriv j f) (iteratedDeriv (n-k) f x) x := by
      rw [show n-k = j+1 by unfold j; omega]
      exact h.step hj (hs (Ioo_subset_Icc_self hx))
    have hv := h₂.varies h₁.cont hd
    obtain ⟨hm,he⟩ := anchor_est ha.1 hv h₁
    exact (ih (by omega)).down h.small.1 h₂ h₁ (Polynomial.continuous _).continuousOn
      hd (fun x _ => by simpa only [descend_deriv] using
        (descend n α l r f (k+1)).hasDerivAt x) hm (descend_anchor _ _ _ _ _ _) he


theorem slope (hk : k < n) :
    FixedSign (fun x => (descend n α l r f k).eval x) l r :=
  (h.decrease ha hk).sign h.small.2 (h.signed ha (by omega) (by omega))
    (Polynomial.continuous _).continuousOn

theorem ordered : OrderedAbs (descend n α l r f (n-1)) l r := by
  have hn := h.order
  have h₁ := h.slope ha (k := n-1) (by omega)
  have h₂ := h.slope ha (k := n-2) (by omega)
  apply h₁.abs_order
  apply h₂.varies h₁.cont
  intro t _
  have ht := (descend n α l r f (n-1)).hasDerivAt t
  rwa [show n-1 = n-2+1 by omega,descend_deriv,← show n-1 = n-2+1 by omega] at ht

theorem relative :
    Relative (deriv f) (fun x => (descend n α l r f (n-1)).eval x) l r η := by
  have hn := h.order
  simpa only [show n-(n-1) = 1 by omega,iteratedDeriv_one] using
    h.decrease ha (k := n-1) (by omega)

theorem first : FixedSign (deriv f) l r := by
  simpa only [iteratedDeriv_one] using h.signed ha (j := 1) le_rfl
    (le_trans (by decide : 1 ≤ 2) h.order)

theorem source : ContinuousOn f (Icc l r) ∧
    ∀ t ∈ Ioo l r, HasDerivAt f (deriv f t) t := by
  have hs := Icc_subset_Icc ha.2.1.1.1 ha.2.2.1.1.2
  have hn := h.order
  refine ⟨fun x hx => (h.diff _ (hs hx)).continuousAt.continuousWithinAt,?_⟩
  intro t ht
  simpa using h.step (j := 0) (by omega) (hs (Ioo_subset_Icc_self ht))

end Data
end Cell
end ReturnLaws
