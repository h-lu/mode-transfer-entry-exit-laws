module

public import Statement
public import Proofs.CellCount

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Fixed degree extrapolation on an arbitrary cell -/

namespace Cell
variable {n j k : ℕ} {T a b l r t u x y z e C α : ℝ} {f g : ℝ → ℝ}
open Polynomial
variable {p : Polynomial ℝ} {M K : ℝ}

theorem lagrange_bound (n : ℕ) (L : Polynomial ℝ →ₗ[ℝ] ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ n → ∀ M ≥ (0:ℝ),
      (∀ x ∈ Icc (0:ℝ) (1/2), |p.eval x| ≤ M) → |L p| ≤ K*M := by
  let s := Finset.range (n+1)
  let v := fun i : ℕ => (i:ℝ)/(2*(n+1:ℝ))
  let w := fun i => |L (Lagrange.basis s v i)|
  have h₀ : 0 < 2*(n+1:ℝ) := by positivity
  have hi : InjOn v (↑s : Set ℕ) := by
    intro i _ j _ hij
    exact_mod_cast (div_left_inj₀ h₀.ne').mp hij
  have hv (i) (hi : i ∈ s) : v i ∈ Icc (0:ℝ) (1/2) := by
    have h : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    unfold v
    exact ⟨by positivity,(div_le_iff₀ h₀).mpr (by linarith)⟩
  refine ⟨max 1 (∑ i ∈ s, w i),le_max_left _ _,?_⟩
  intro p hp M hM h
  have hd : p.degree < (s.card : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    simp only [s,Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hp
  rw [Lagrange.eq_interpolate hi hd,Lagrange.interpolate_apply,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i h' => ?_
  rw [Polynomial.C_mul',map_smul,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h _ (hv i h')) (abs_nonneg _)

def line (a b : ℝ) : Polynomial ℝ := Polynomial.C (b-a) * X + Polynomial.C a

theorem line_degree (hab : a ≠ b) : (line a b).natDegree = 1 := by
  have hh := natDegree_C_mul_X (b-a) (sub_ne_zero.mpr hab.symm)
  rw [line,natDegree_add_eq_left_of_natDegree_lt (by rw [hh]; simp),hh]

theorem line_lead (hab : a ≠ b) : (line a b).leadingCoeff = b-a := by
  rw [leadingCoeff,line_degree hab]
  simp [line]

theorem line_eval (a b t : ℝ) : (line a b).eval t = (b-a)*t+a := by simp [line]

theorem line_bound (hp : p.natDegree ≤ n) (hab : a ≠ b) :
    (p.comp (line a b)).natDegree ≤ n :=
  natDegree_comp_le.trans (by rw [line_degree hab,mul_one]; exact hp)

def Extrapolate (n : ℕ) (K : ℝ) :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ n → ∀ a b, a ≠ b → ∀ M : ℝ, 0 ≤ M →
    (∀ t ∈ Icc (0:ℝ) (1/2), |p.eval ((b-a)*t+a)| ≤ M) → |p.eval b| ≤ K*M

theorem extrapolate (n : ℕ) : ∃ K, 1 ≤ K ∧ Extrapolate n K := by
  obtain ⟨K,hK,h⟩ := lagrange_bound n (leval 1)
  refine ⟨K,hK,?_⟩
  intro p hp a b hab M hM he
  have hh := h _ (line_bound hp hab) M hM (fun t ht => by
    rw [eval_comp,line_eval]; exact he _ ht)
  simpa only [leval_apply,eval_comp,line_eval,mul_one,sub_add_cancel] using hh


theorem band_estimate (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Polynomial ℝ, p.natDegree = n →
      ∀ a b : ℝ, a < b → ∀ M ≥ (0:ℝ), (∀ x ∈ Icc a b, |p.eval x| ≤ M) →
      |p.leadingCoeff| * (b-a)^n ≤ K*M := by
  obtain ⟨K,hK,h⟩ := lagrange_bound n (lcoeff ℝ n)
  refine ⟨K,hK,?_⟩
  intro p hp a b hab M hM he
  have hd := line_degree hab.ne
  have he' : (p.comp (line a b)).coeff n = p.leadingCoeff*(b-a)^n := by
    simpa only [hp,hd,mul_one,line_lead hab.ne] using
      (coeff_comp_degree_mul_degree (p := p) (q := line a b) (by rw [hd]; decide))
  have hh := h _ (line_bound hp.le hab.ne) M hM (fun t ht => by
    rw [eval_comp,line_eval]
    apply he
    have ht₀ := mul_nonneg (sub_nonneg.mpr hab.le) ht.1
    have ht₁ := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab.le)
    constructor <;> linarith)
  rwa [lcoeff_apply,he',abs_mul,abs_pow,abs_of_pos (sub_pos.mpr hab)] at hh

def OrderedAbs (p : Polynomial ℝ) (l r : ℝ) :=
  MonotoneOn (fun s => |p.eval s|) (Icc l r) ∨ AntitoneOn (fun s => |p.eval s|) (Icc l r)

theorem Extrapolate.left (h : Extrapolate n K) (hK : 1 ≤ K) (hp : p.natDegree ≤ n)
    (hm : OrderedAbs p l r) (hx : x ∈ Ioo l r) (hd : x-l ≤ r-x)
    (hy : y ∈ Icc l x) : |p.eval y| ≤ K * |p.eval x| := by
  have hlr := hx.1.trans hx.2
  have hx' := Ioo_subset_Icc_self hx
  have hy' : y ∈ Icc l r := ⟨hy.1,hy.2.trans hx.2.le⟩
  rcases hm with h₁|h₁
  · exact (h₁ hy' hx' hy.2).trans (le_mul_of_one_le_left (abs_nonneg _) hK)
  apply (h₁ (left_mem_Icc.mpr hlr.le) hy' hy.1).trans
  apply h p hp r l hlr.ne' _ (abs_nonneg _)
  intro t ht
  have h₀ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlr.le) ht.1
  have h' := mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr hlr.le)
  exact h₁ hx' ⟨by linarith,by linarith⟩ (by linarith)

theorem Extrapolate.right (h : Extrapolate n K) (hK : 1 ≤ K) (hp : p.natDegree ≤ n)
    (hm : OrderedAbs p l r) (hx : x ∈ Ioo l r) (hd : r-x ≤ x-l)
    (hy : y ∈ Icc x r) : |p.eval y| ≤ K * |p.eval x| := by
  have hlr := hx.1.trans hx.2
  have hx' := Ioo_subset_Icc_self hx
  have hy' : y ∈ Icc l r := ⟨hx.1.le.trans hy.1,hy.2⟩
  rcases hm with h₁|h₁
  · apply (h₁ hy' (right_mem_Icc.mpr hlr.le) hy.2).trans
    apply h p hp l r hlr.ne _ (abs_nonneg _)
    intro t ht
    have h₀ := mul_nonneg (sub_nonneg.mpr hlr.le) ht.1
    have h' := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hlr.le)
    exact h₁ ⟨by linarith,by linarith⟩ hx' (by linarith)
  · exact (h₁ hx' hy' hy.1).trans (le_mul_of_one_le_left (abs_nonneg _) hK)

end Cell
end ReturnLaws
