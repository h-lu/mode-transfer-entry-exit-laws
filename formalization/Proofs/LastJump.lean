module

public import Statement
public import Proofs.OrderedIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Collecting the paths by their last switch -/

namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {n k p : ℕ} {a b s t x M L : ℝ} {D : Blocks n k}

abbrev changes (f : Fin (p+1) → Fin k) := ∀ i : Fin p, f i.castSucc ≠ f i.succ

def appendLabel (f : Fin (p+1) → Fin k) (j : Fin k) : Fin (p+2) → Fin k :=
  Fin.snoc (α := fun _ => Fin k) f j

@[simp] theorem append_last (f : Fin (p+1) → Fin k) (j : Fin k) :
    appendLabel f j (Fin.last (p+1)) = j := Fin.snoc_last (α := fun _ => Fin k) j f

@[simp] theorem append_cast (f : Fin (p+1) → Fin k) (j : Fin k) (i : Fin (p+1)) :
    appendLabel f j i.castSucc = f i := Fin.snoc_castSucc (α := fun _ => Fin k) j f i

theorem changes_iff (f : Fin (p+2) → Fin k) :
    changes f ↔ changes (p := p) (fun i => f i.castSucc) ∧
      f (Fin.last (p+1)) ≠ f (Fin.last p).castSucc := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.succ_castSucc] using h i.castSucc,
      by simpa only [Fin.succ_last] using (h (Fin.last p)).symm⟩
  · rintro ⟨h,hl⟩ i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.succ_last] using hl.symm
    | cast i => simpa only [Fin.succ_castSucc] using h i

theorem changes_append (f : Fin (p+1) → Fin k) (j : Fin k) :
    changes (appendLabel f j) ↔ changes f ∧ j ≠ f (Fin.last p) := by
  rw [changes_iff]
  simp only [append_last,append_cast]

theorem sum_append {E : Type} [AddCommMonoid E] (F : (Fin (p+2) → Fin k) → E) :
    ∑ f, F f = ∑ j, ∑ f, F (appendLabel f j) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (p+2) => Fin k)).sum_comp F,Fintype.sum_prod_type]
  rfl

theorem M_zero (D : Blocks n k) (e t s : ℝ) : D.M e 0 t s = D.free e t s := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin k))
  intro f
  simp only [Fin.forall_fin_zero,ite_true,ordered]
  rfl

theorem block_product (D : Blocks n k) (i j : Fin k) (x : ℝ) {X Y : Op n}
    (hX : X * D.pr j = X) (hY : D.pr i * Y = Y) :
    X * D.coupling x * Y = if j = i then 0 else X * D.B x * Y := by
  have eq (A : Op n) : X * A * Y = X * (D.pr j * A * D.pr i) * Y := by
    rw [← mul_assoc,← mul_assoc,hX,mul_assoc (X*A),hY]
  rw [eq,D.coupling_block]
  split
  · simp
  · exact (eq _).symm

namespace Bounded

theorem ordered_append (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (f : Fin (p+1) → Fin k) (j : Fin k) :
    D.ordered e s (p+1) (appendLabel f j) t id =
      ∫ x in s..t, D.U e j t x * D.B x * D.ordered e s p f x id := by
  rw [h.ordered_succ e hs ht]
  simp only [append_last,append_cast]


theorem integrate_append (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (f : Fin (p+1) → Fin k) (j : Fin k) :
    (∫ x in s..t, D.U e j t x * D.coupling x *
      (if changes f then D.ordered e s p f x id else 0)) =
    if changes (appendLabel f j) then D.ordered e s (p+1) (appendLabel f j) t id else 0 := by
  by_cases hf : changes f
  · simp only [ite_eq_left hf,changes_append,h.ordered_append e hs ht]
    by_cases hj : j = f (Fin.last p)
    · rw [ite_eq_right (show ¬(changes f ∧ j ≠ f (Fin.last p)) from fun z => z.2 hj)]
      trans ∫ _ in s..t, (0 : Op n)
      swap
      · simp
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [D.block_product _ _ _ (D.U_pr _ _ _ _) (h.pr_ordered e hs (uIcc_subset_Icc hs ht hx) p f)]
      simp [hj]
    · rw [ite_eq_left (And.intro hf hj)]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [D.block_product _ _ _ (D.U_pr _ _ _ _) (h.pr_ordered e hs (uIcc_subset_Icc hs ht hx) p f),
        ite_eq_right hj]
  · simp [changes_append,hf]

theorem M_succ (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (p : ℕ) :
    D.M e (p+1) t s = ∫ x in s..t, D.free e t x * D.coupling x * D.M e p x s := by
  rw [Blocks.M,sum_append]
  simp only [free,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Blocks.M,Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      exact fun f _ => (h.integrate_append e hs ht f j).symm
    intro f _
    by_cases hf : ∀ i : Fin p, f i.castSucc ≠ f i.succ
    · simp only [ite_eq_left hf]
      exact cII (((h.cU_rev e j ht).mul h.cCoupling).mul
        (h.cOrdered e hs p f continuous_id)) hs ht
    · simp [hf]
  intro j _
  exact cII (((h.cU_rev e j ht).mul h.cCoupling).mul (h.cM e hs p)) hs ht

end Bounded
end Blocks
end ReturnLaws
