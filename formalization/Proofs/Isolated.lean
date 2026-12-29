module

public import Statement
public import Proofs.Evolution
public import Proofs.Blocks
public import Proofs.Comparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Independent blocks with the full diagonal connection -/

set_option synthInstance.maxHeartbeats 160000
variable {n k : ℕ} {a b s t x y e L M K : ℝ}

theorem energy_norm {v : ℝ → Vec n} (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, ∃ w, HasDerivWithinAt v w (Icc s t) x ∧
       ⟪v x, w⟫ ≤ K * ‖v x‖^2) :
    ‖v t‖ ≤ Real.exp (K*(t-s)) * ‖v s‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [mul_pow,mul_comm,← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (K*(t-s)) = 2*K*t - 2*K*s by push_cast; ring]
  apply exp_compare (g := fun x => 2*K*x) (f := fun x => ‖v x‖^2) hst
  intro x hx
  obtain ⟨w,hw,hle⟩ := h x hx
  refine ⟨_,_, hw.norm_sq, (hasDerivAt_id' x).hasDerivWithinAt.const_mul (2*K), ?_⟩
  linarith

theorem inner_B_le (B : Op n) (h : ‖B‖ ≤ L) (v : Vec n) :
    ⟪v,B v⟫ ≤ L * ‖v‖^2 := by
  calc
    _ ≤ ‖v‖ * ‖B v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v‖ * (L * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((B.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

namespace Blocks
variable {D : Blocks n k}

theorem pr_isolated (D : Blocks n k) (i : Fin k) (e x : ℝ) :
    D.pr i * D.isolated e i x = D.isolated e i x := by
  unfold isolated
  rw [← mul_assoc,← mul_assoc,pr_sq]

theorem isolated_pr (D : Blocks n k) (i : Fin k) (e x : ℝ) :
    D.isolated e i x * D.pr i = D.isolated e i x := by
  unfold isolated
  rw [mul_assoc,pr_sq]

theorem P_pr (D : Blocks n k) (e : ℝ) (i : Fin k) (t s : ℝ) :
    D.P e i t s * D.pr i = D.P e i t s := by
  unfold P
  rw [mul_assoc,pr_sq]

namespace Bounded

theorem self_P (h : D.Bounded a b M L) (e : ℝ) (i : Fin k) (hs : s ∈ Icc a b) :
    D.P e i s s = D.pr i := by
  unfold P
  rw [(evolves_of_continuous (h.cIsolated e i) e).self hs,one_mul]

theorem dP (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun u => D.P e i u s)
      ((1/e) • (D.isolated e i t * D.P e i t s)) (Icc a b) t := by
  simpa only [P,op_smul_mul,mul_assoc] using!
    ((evolves_of_continuous (h.cIsolated e i) e).forward ht hs).mul_const (D.pr i)

theorem pr_P (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.pr i * D.P e i t s = D.P e i t s := by
  let Y := fun x => D.pr i * D.P e i x s - D.P e i x s
  have d : ∀ x ∈ Icc a b, HasDerivWithinAt Y 0 (Icc a b) x := by
    intro x hx
    have p := h.dP e i hx hs
    simpa only [Y,op_mul_smul,← mul_assoc,pr_isolated,sub_self] using!
      (p.const_mul (D.pr i)).fun_sub p
  have heq := equation_const d ht hs
  simpa only [Y, h.self_P e i hs,pr_sq,sub_self,sub_eq_zero] using heq

theorem chain_P (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.P e i t x * D.P e i x s = D.P e i t s := by
  rw [P,mul_assoc,h.pr_P e i hx hs,P,← mul_assoc,
    (evolves_of_continuous (h.cIsolated e i) e).chain ht hx hs]
  rfl


theorem inner_isolated (h : D.Bounded a b M L) (he : e ≠ 0) (i : Fin k)
    (ht : t ∈ Icc a b) (v : Vec n) :
    ⟪v,(1/e) • D.isolated e i t v⟫ = ⟪D.pr i v,D.B t (D.pr i v)⟫ := by
  rw [real_inner_smul_right]
  change 1/e * ⟪v,D.pr i (D.J t (D.pr i v) + e • D.B t (D.pr i v))⟫ = _
  rw [← pr_adj,inner_add_right,h.skew ht,real_inner_smul_right,zero_add,
    ← mul_assoc,one_div, inv_mul_cancel₀ he,one_mul]

theorem norm_P (h : D.Bounded a b M L) (he : e ≠ 0) (hK : 0 < K)
    (hB : ∀ x ∈ Icc a b, ‖D.B x‖ ≤ K)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hst : s ≤ t) (i : Fin k) :
    ‖D.P e i t s‖ ≤ Real.exp (K*(t-s)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro v
  let w := fun u => evol (D.isolated e i) e u s (D.pr i v)
  obtain ⟨w0,dw⟩ := evol_vector (e := e) (h.cIsolated e i) hs (D.pr i v)
  have hw : ‖w s‖ ≤ ‖v‖ := by rw [show w s = D.pr i v from w0]; exact D.pr_norm _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)
  apply energy_norm (v := w) hst
  intro x hx
  have sub := Icc_subset_Icc hs.1 ht.2
  have hx' := sub hx
  refine ⟨_,(dw x hx').mono sub,?_⟩
  rw [h.inner_isolated he i hx']
  exact (inner_B_le _ (hB x hx') _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (D.pr_norm _ _) _) hK.le)

theorem self_U (h : D.Bounded a b M L) (e : ℝ) (i : Fin k) (hs : s ∈ Icc a b) :
    D.U e i s s = D.pr i := by simp [U,h.self_P e i hs]

theorem pr_U (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.pr i * D.U e i t s = D.U e i t s := by
  rw [U,op_mul_smul,h.pr_P e i ht hs]

theorem chain_U (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.U e i t x * D.U e i x s = D.U e i t s := by
  change (discount (D.gap i) e t x • D.P e i t x) *
    (discount (D.gap i) e x s • D.P e i x s) = _
  rw [op_smul_mul,op_mul_smul,smul_smul,discount_chain (h.cGap i) e ht hx hs,
    h.chain_P e i ht hx hs]
  rfl

theorem cU (h : D.Bounded a b M L) (e : ℝ) (i : Fin k) (hs : s ∈ Icc a b) :
    ContinuousOn (fun x => D.U e i x s) (Icc a b) :=
  (discount_cont (h.cGap i) e hs).smul (fun _ hx => (h.dP e i hx hs).continuousWithinAt)

theorem cU_rev (h : D.Bounded a b M L) (e : ℝ) (i : Fin k) (ht : t ∈ Icc a b) :
    ContinuousOn (D.U e i t) (Icc a b) :=
  (discount_rev_cont (h.cGap i) e ht).smul
    ((evol_reverse_cont (h.cIsolated e i) e ht).mul continuousOn_const)

end Bounded

theorem U_pr (D : Blocks n k) (e : ℝ) (i : Fin k) (t s : ℝ) :
    D.U e i t s * D.pr i = D.U e i t s := by
  rw [U,op_smul_mul,P_pr]

theorem off_U (h : D.Bounded a b M L) (e : ℝ) {i j : Fin k} (hij : i ≠ j)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (x y : ℝ) :
    D.U e i x y * D.U e j t s = 0 := by
  rw [← D.U_pr e i x y,mul_assoc,← h.pr_U e j ht hs,← mul_assoc (D.pr i),
    D.pr_disjoint hij,zero_mul,mul_zero]

theorem loss_factor (D : Blocks n k) (e s x t : ℝ) (i j : Fin k) :
    D.U e j t x * D.B x * D.U e i x s =
      Real.exp (-D.loss i j s x t/e) • (D.P e j t x * D.B x * D.P e i x s) := by
  unfold U loss
  rw [op_smul_mul,op_smul_mul,op_mul_smul,smul_smul,← Real.exp_add,← add_div,
    ← neg_add,add_comm]

end Blocks
end ReturnLaws
