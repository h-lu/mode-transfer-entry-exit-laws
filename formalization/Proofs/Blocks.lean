module

public import Statement
public import Proofs.Scalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Orthogonal block projections and skew rotations -/

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 160000

theorem mat_apply (A : Op n) (v : Vec n) (i : Fin n) :
    A v i = (mat A).mulVec v.ofLp i := by
  let T := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
  change A v i = (T.symm A).mulVec v.ofLp i
  conv => lhs; rw [← T.apply_symm_apply A]
  rfl

theorem mat_entry (A : Op n) (i j : Fin n) : mat A i j = A (axis j) i := by
  rw [mat_apply,Matrix.mulVec_apply,dotProduct]
  simp [axis,PiLp.single_apply]

theorem mat_star (A : Op n) : mat (star A) = star (mat A) := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A

theorem op_skew (A : Op n) (h : ∀ i j, mat A i j = -mat A j i)
    (v : Vec n) : ⟪v,A v⟫ = 0 := by
  have hstar : star A = -A := by
    apply mat_injective
    rw [mat_star,show mat (-A) = -mat A from map_neg _ _]
    ext i j
    simpa using h j i
  have eq := ContinuousLinearMap.adjoint_inner_left A v v
  rw [← ContinuousLinearMap.star_eq_adjoint,hstar,neg_apply,inner_neg_left,real_inner_comm v (A v)] at eq
  linarith

namespace Blocks
variable (D : Blocks n k) {a b M L e t s : ℝ}

theorem mat_pr (i : Fin k) :
    mat (D.pr i) = Matrix.diagonal (fun j => if D.label j = i then 1 else 0) := by
  unfold pr
  rw [mat_op]
  ext p q
  by_cases h : p = q <;> simp [h]

@[simp] theorem pr_apply (i : Fin k) (v : Vec n) (j : Fin n) :
    D.pr i v j = if D.label j = i then v j else 0 := by
  rw [mat_apply,mat_pr,Matrix.mulVec_diagonal]
  split <;> simp

theorem pr_adj (i : Fin k) (v w : Vec n) :
    ⟪D.pr i v,w⟫ = ⟪v,D.pr i w⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pr_apply]
  split <;> simp

theorem pr_norm (i : Fin k) (v : Vec n) : ‖D.pr i v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  rw [pr_apply]
  split <;> simp [sq_nonneg]

theorem norm_pr (i : Fin k) : ‖D.pr i‖ ≤ 1 :=
  (D.pr i).opNorm_le_bound zero_le_one (fun x => by simpa using D.pr_norm i x)

@[simp] theorem pr_sq (i : Fin k) : D.pr i * D.pr i = D.pr i := by
  ext v j
  by_cases hj : D.label j = i <;> simp [hj]

theorem pr_disjoint {i j : Fin k} (h : i ≠ j) : D.pr i * D.pr j = 0 := by
  ext v p
  by_cases hp : D.label p = i <;> simp [hp,h]

theorem pr_mul (i j : Fin k) : D.pr i * D.pr j = if i = j then D.pr i else 0 := by
  split
  · subst j; exact D.pr_sq _
  · exact D.pr_disjoint ‹_›

theorem sum_pr : ∑ i, D.pr i = 1 := by
  apply mat_injective
  unfold mat
  rw [map_sum,map_one]
  ext p q
  change (∑ i, mat (D.pr i)) p q = (1 : Matrix (Fin n) (Fin n) ℝ) p q
  rw [Matrix.sum_apply]
  by_cases h : p = q <;> simp [mat_pr,h,Matrix.one_apply]

theorem pr_J (hD : D.Bounded a b M L) (ht : t ∈ Icc a b) (i : Fin k) :
    D.pr i * D.J t = D.J t * D.pr i := by
  apply mat_injective
  rw [mat_mul,mat_mul,mat_pr]
  ext p q
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hp : D.label p = D.label q
  · rw [hp,mul_comm]
  · rw [((hD.2.2.2.2.2 t ht).2.2 p q).2 hp,mul_zero,zero_mul]

theorem pr_rates (x : ℝ) (i : Fin k) :
    (∑ j, D.rate j x • D.pr j) * D.pr i = D.rate i x • D.pr i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [op_smul_mul,pr_sq]
  · intro j _ hj
    rw [op_smul_mul,pr_disjoint _ hj]
    ext v; simp
  · simp

theorem pr_axis (i : Fin k) (j : Fin n) :
    D.pr i (axis j) = if D.label j = i then axis j else 0 := by
  ext p
  by_cases hp : p = j
  · subst p
    split <;> simp_all
  · split <;> simp [axis,hp]


/-- What remains after the independent diagonal corrections have been removed. -/
def coupling (x : ℝ) := D.B x - ∑ i, D.pr i * D.B x * D.pr i

theorem coupling_block (i j : Fin k) (x : ℝ) :
    D.pr i * D.coupling x * D.pr j =
      if i = j then 0 else D.pr i * D.B x * D.pr j := by
  have hsum : D.pr i * (∑ p, D.pr p * D.B x * D.pr p) = D.pr i * D.B x * D.pr i := by
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [← mul_assoc,← mul_assoc,pr_sq]
    · intro p _ hp
      rw [← mul_assoc,← mul_assoc,pr_disjoint _ hp.symm,zero_mul,zero_mul]
    · simp
  unfold coupling
  rw [mul_sub,hsum,sub_mul,mul_assoc (D.pr i * D.B x),pr_mul]
  split
  · subst j; simp
  · simp

theorem split_coefficient (x e : ℝ) (i : Fin k) :
    (D.A e x - e • D.coupling x) * D.pr i = D.rate i x • D.pr i + D.J x * D.pr i +
      e • (D.pr i * D.B x * D.pr i) := by
  have hsum : (∑ j, D.pr j * D.B x * D.pr j) * D.pr i = D.pr i * D.B x * D.pr i := by
    rw [Finset.sum_mul,Finset.sum_eq_single i]
    · rw [mul_assoc,pr_sq]
    · intro j _ hj
      rw [mul_assoc,pr_disjoint _ hj,mul_zero]
    · simp
  have sub : e • D.coupling x =
      e • D.B x - e • (∑ j, D.pr j * D.B x * D.pr j) := smul_sub _ _ _
  unfold A
  rw [sub,sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right,add_mul,add_mul,op_smul_mul,
    pr_rates,hsum]

namespace Bounded
variable {D}

theorem rates (h : D.Bounded a b M L) (i : Fin k) :
    ContinuousOn (D.rate i) (Icc a b) := (h.2.2.2.2.1 i).1

theorem skew (h : D.Bounded a b M L) (ht : t ∈ Icc a b) (v : Vec n) :
    ⟪v,D.J t v⟫ = 0 :=
  op_skew _ (fun i j => ((h.2.2.2.2.2 t ht).2.2 i j).1) v

theorem cB (h : D.Bounded a b M L) : ContinuousOn D.B (Icc a b) := h.2.2.2.1
theorem cJ (h : D.Bounded a b M L) : ContinuousOn D.J (Icc a b) := h.2.2.1
theorem norm_B (h : D.Bounded a b M L) (ht : t ∈ Icc a b) : ‖D.B t‖ ≤ L :=
  (h.2.2.2.2.2 t ht).2.1

theorem cA (h : D.Bounded a b M L) (e : ℝ) : ContinuousOn (D.A e) (Icc a b) := by
  unfold A
  exact ((continuousOn_finsetSum _ (fun i _ => (h.rates i).smul continuousOn_const)).add h.cJ).add
    (h.cB.const_smul e)

theorem cIsolated (h : D.Bounded a b M L) (e : ℝ) (i : Fin k) :
    ContinuousOn (D.isolated e i) (Icc a b) :=
  (continuousOn_const.mul (h.cJ.add (h.cB.const_smul e))).mul continuousOn_const

theorem cCoupling (h : D.Bounded a b M L) : ContinuousOn D.coupling (Icc a b) :=
  h.cB.sub (continuousOn_finsetSum _ (fun _ _ =>
    (continuousOn_const.mul h.cB).mul continuousOn_const))

theorem cTop (h : D.Bounded a b M L) : ContinuousOn D.topRate (Icc a b) := by
  let _ : NeZero k := ⟨h.1.ne'⟩
  have ht : D.topRate = Finset.univ.sup' Finset.univ_nonempty D.rate := by
    ext x
    rw [Finset.sup'_apply,Finset.sup'_univ_eq_ciSup]
    rfl
  rw [ht]
  exact ContinuousOn.finset_sup' _ (fun i _ => h.rates i)

theorem cGap (h : D.Bounded a b M L) (i : Fin k) :
    ContinuousOn (D.gap i) (Icc a b) := h.cTop.sub (h.rates i)

end Bounded

theorem le_top (i : Fin k) (t : ℝ) : D.rate i t ≤ D.topRate t :=
  le_csSup (finite_range (fun i => D.rate i t)).bddAbove (mem_range_self _)

theorem gap_nonneg (i : Fin k) (t : ℝ) : 0 ≤ D.gap i t := sub_nonneg.mpr (D.le_top _ _)

end Blocks
end ReturnLaws

