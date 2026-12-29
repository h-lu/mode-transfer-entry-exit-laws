module

public import Statement
public import Proofs.Tails

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A single admissible coupling in prescribed blocks -/

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 160000

def unitOp (p q : Fin n) : Op n := (coordinate q).smulRight (axis p)

@[simp] theorem unitOp_apply (p q : Fin n) (v : Vec n) :
    unitOp p q v = coordinate q v • axis p := rfl

@[simp] theorem unitOp_norm (p q : Fin n) : ‖unitOp p q‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [unitOp_apply,norm_smul,norm_axis,Real.norm_eq_abs,mul_one,one_mul]
      using coord_le v q
  · simpa using (unitOp p q).le_opNorm (axis q)

theorem op_smul_zero (r : ℝ) : r • (0 : Op n) = 0 := by ext; simp

theorem evol_zero (n : ℕ) (e s t : ℝ) : evol (fun _ => (0 : Op n)) e t s = 1 := by
  unfold evol
  apply (hasSum_single (f := fun p => picard (fun _ => (0 : Op n)) e s p t) 0
    (by
      intro p hp
      cases p with
      | zero => contradiction
      | succ p => simp [picard,op_smul_zero])).tsum_eq.trans
  rfl

namespace Blocks
variable {D : Blocks n k} {M L a b s t e : ℝ}

theorem pr_unit (D : Blocks n k) (i : Fin k) (p q : Fin n) :
    D.pr i * unitOp p q = if D.label p = i then unitOp p q else 0 := by
  ext v
  split <;> simp_all [pr_axis]

theorem unit_pr (D : Blocks n k) (i : Fin k) (p q : Fin n) :
    unitOp p q * D.pr i = if D.label q = i then unitOp p q else 0 := by
  have eq (v : Vec n) : coordinate q (D.pr i v) = if D.label q = i then coordinate q v else 0 :=
    D.pr_apply i v q
  ext v
  split <;> simp_all

def OffDiag (D : Blocks n k) := ∀ x, D.J x = 0 ∧ ∀ i, D.pr i * D.B x * D.pr i = 0

theorem OffDiag.projection (h : D.OffDiag) (e : ℝ) (i : Fin k) (t s : ℝ) :
    D.P e i t s = D.pr i := by
  have hi : D.isolated e i = fun _ => 0 := by
    ext1 x
    rw [isolated,(h x).1,zero_add,op_mul_smul,op_smul_mul,(h x).2 i]
    exact op_smul_zero _
  rw [P,hi,evol_zero,one_mul]

theorem OffDiag.discount (h : D.OffDiag) (e : ℝ) (i : Fin k) (t s : ℝ) :
    D.U e i t s = ReturnLaws.discount (D.gap i) e t s • D.pr i := by
  rw [U,h.projection]
  rfl

theorem OffDiag.coupling (h : D.OffDiag) (x : ℝ) : D.coupling x = D.B x := by
  simp [Blocks.coupling,(h x).2]

theorem OffDiag.free_unit (h : D.OffDiag) (e t s : ℝ) (p q : Fin n) :
    D.free e t s * unitOp p q = ReturnLaws.discount (D.gap (D.label p)) e t s • unitOp p q := by
  rw [free,Finset.sum_mul,Finset.sum_eq_single (D.label p)]
  · rw [h.discount,op_smul_mul,pr_unit,ite_eq_left rfl]
  · intro i _ hi
    rw [h.discount,op_smul_mul,pr_unit,ite_eq_right hi.symm]
    exact op_smul_zero _
  · simp

theorem OffDiag.unit_free (h : D.OffDiag) (e t s : ℝ) (p q : Fin n) :
    unitOp p q * D.free e t s = ReturnLaws.discount (D.gap (D.label q)) e t s • unitOp p q := by
  rw [free,Finset.mul_sum,Finset.sum_eq_single (D.label q)]
  · rw [h.discount,op_mul_smul,unit_pr,ite_eq_left rfl]
  · intro i _ hi
    rw [h.discount,op_mul_smul,unit_pr,ite_eq_right hi.symm]
    exact op_smul_zero _
  · simp


def edge (f : Fin n → Fin k) (r : Fin k → ℝ → ℝ) (L : ℝ) (p q : Fin n) : Blocks n k :=
  ⟨f,r,fun _ => 0,fun _ => L • unitOp p q⟩

variable {f : Fin n → Fin k} {r : Fin k → ℝ → ℝ} {p q : Fin n}

theorem edge_off (r : Fin k → ℝ → ℝ) (L : ℝ) (hp : f p ≠ f q) :
    (edge f r L p q).OffDiag := by
  intro x
  refine ⟨rfl,fun i => ?_⟩
  let D := edge f r L p q
  change D.pr i * (L • unitOp p q) * D.pr i = 0
  rw [op_mul_smul,op_smul_mul,pr_unit]
  by_cases hi : f p = i
  · have hi' : D.label p = i := hi
    have hq : D.label q ≠ i := hi ▸ hp.symm
    rw [ite_eq_left hi',unit_pr,ite_eq_right hq,op_smul_zero]
  · rw [ite_eq_right (show D.label p ≠ i from hi),zero_mul,op_smul_zero]

theorem edge_bounded (hk : 0 < k) (hL : 0 < L) (hf : Function.Surjective f)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b) ∧ ∀ x ∈ Icc a b, |r i x| ≤ M)
    (p q : Fin n) : (edge f r L p q).Bounded a b M L := by
  refine ⟨hk,hf,continuousOn_const,continuousOn_const,hr,fun _ _ => ?_⟩
  simp [edge,norm_smul,Real.norm_eq_abs,abs_of_pos hL,hL.le]

theorem integral_smul_op (f : ℝ → ℝ) (B : Op n) :
    (∫ x in s..t, f x • B) = (∫ x in s..t, f x) • B :=
  intervalIntegral.integral_smul_const f B

theorem edge_first (h : (edge f r L p q).Bounded a b M L) (hp : f p ≠ f q) (e : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (edge f r L p q).M e 1 t s =
      ((∫ x in s..t, discount (rateGap r (f p)) e t x *
          discount (rateGap r (f q)) e x s) * L) • unitOp p q := by
  have ho := edge_off r L hp
  let D := edge f r L p q
  rw [h.M_succ e hs ht 0,← smul_smul,← integral_smul_op]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [M_zero,ho.coupling]
  change D.free e t x * (L • unitOp p q) * D.free e x s = _
  rw [op_mul_smul,ho.free_unit,op_smul_mul,op_smul_mul,ho.unit_free,
    smul_smul,smul_smul,smul_smul,mul_comm L,mul_right_comm _ L]
  rfl

theorem edge_higher (h : (edge f r L p q).Bounded a b M L) (hp : f p ≠ f q) (e : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (m : ℕ) :
    (edge f r L p q).M e (m+2) t s = 0 := by
  have ho := edge_off r L hp
  have hz : unitOp p q * unitOp p q = 0 := by
    have hq : q ≠ p := (ne_of_apply_ne f hp).symm
    ext v
    simp [hq]
  induction m generalizing t with
  | zero =>
    rw [h.M_succ e hs ht 1]
    trans ∫ _ in s..t, (0 : Op n)
    swap
    · simp
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [ho.coupling,edge_first h hp e hs (uIcc_subset_Icc hs ht hx),mul_assoc]
    change _ * ((L • unitOp p q) * (_ • unitOp p q)) = 0
    rw [op_smul_mul,op_mul_smul _ (unitOp p q),hz,op_smul_zero,op_smul_zero,mul_zero]
  | succ m ih =>
    rw [h.M_succ e hs ht (m+2)]
    trans ∫ _ in s..t, (0 : Op n)
    swap
    · simp
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [ih (uIcc_subset_Icc hs ht hx),mul_zero]


theorem edge_exact (h : (edge f r L p q).Bounded a b M L) (hp : f p ≠ f q)
    (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (edge f r L p q).V e t s - (edge f r L p q).M e 0 t s =
      (edge f r L p q).M e 1 t s := by
  rw [← first_tail]
  apply (tail_hasSum (h.hasSum_M he.ne' hs ht) 0).unique
  exact hasSum_single (f := fun m => (edge f r L p q).M e (m+1) t s) 0 (fun m hm => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact edge_higher h hp e hs ht m)

theorem edge_lower (h : (edge f r L p q).Bounded a b M L) (hp : f p ≠ f q)
    (hL : 0 < L) (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hc : (∫ x in s..t, (rateGap r (f q) + rateGap r (f p)) x) ≤ e) :
    (t-s) * (Real.exp (-1) * L) ≤ ‖(edge f r L p q).M e 1 t s‖ := by
  let D := edge f r L p q
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  rw [edge_first h hp e hs ht',norm_smul,unitOp_norm,mul_one,Real.norm_eq_abs,← mul_assoc]
  apply le_trans _ (le_abs_self _)
  apply mul_le_mul_of_nonneg_right _ hL.le
  have cg (i) : ContinuousOn (rateGap r i) (Icc a b) := h.cGap i
  have nn (i) (x : ℝ) (_ : x ∈ Icc a b) : 0 ≤ rateGap r i x := D.gap_nonneg i x
  simp only [Pi.add_apply,intervalIntegral.integral_add (cII (cg _) hs ht')
    (cII (cg _) hs ht')] at hc
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
    (cII ((discount_rev_cont (cg _) e ht').mul (discount_cont (cg _) e hs)) hs ht')
  intro x hx
  dsimp only [Pi.mul_apply]
  rw [switch_discount,Real.exp_le_exp,le_div_iff₀ he,switchLoss]
  have h1 := integral_subinterval (cg (f q)) (nn _) hs.1 le_rfl hx.1 hx.2 ht.2
  have h2 := integral_subinterval (cg (f p)) (nn _) hs.1 hx.1 hx.2 le_rfl ht.2
  linarith

end Blocks
end ReturnLaws
