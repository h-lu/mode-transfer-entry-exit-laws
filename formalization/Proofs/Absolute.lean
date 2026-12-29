module

public import Statement
public import Proofs.Cost
public import Proofs.Interaction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Absolute convergence before cancellations -/
namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {n k : ℕ} {a b e s t x M L R : ℝ} {D : Blocks n k}

def pathK (a b L : ℝ) := Real.exp (L*(b-a)) * max L 1
def countK (k : ℕ) (a b L : ℝ) := (k : ℝ) * pathK a b L

theorem pathK_pos (a b L : ℝ) : 0 < pathK a b L :=
  mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_right _ _))

theorem countK_pos (hk : 0 < k) (a b L : ℝ) : 0 < countK k a b L :=
  mul_pos (Nat.cast_pos.mpr hk) (pathK_pos _ _ _)

namespace Bounded

theorem norm_U (h : D.Bounded a b M L) (hL : 0 < L) (he : 0 < e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (i : Fin k) :
    ‖D.U e i t s‖ ≤ Real.exp (L*(b-a)) * discount (D.gap i) e t s := by
  change ‖discount (D.gap i) e t s • D.P e i t s‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (discount_pos _ _ _ _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (discount_pos _ _ _ _).le
  apply (h.norm_P he.ne' hL (fun _ hx => h.norm_B hx) ht hs hst i).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hs.1) hL.le)

theorem norm_UB (h : D.Bounded a b M L) (hL : 0 < L) (he : 0 < e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (i : Fin k) :
    ‖D.U e i t s * D.B s‖ ≤ pathK a b L * discount (D.gap i) e t s := by
  rw [pathK,mul_right_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul (h.norm_U hL he hs ht hst i)
    ((h.norm_B hs).trans (le_max_left _ _)) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (discount_pos _ _ _ _).le))

theorem mass_test (h : D.Bounded a b M L) (hL : 0 < L) (he : 0 < e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (p : ℕ)
    (f : Fin (p+1) → Fin k) {test : Op n → ℝ} (c : Continuous test) (hr : 0 ≤ R)
    (bound : ∀ Y, test Y ≤ R * ‖Y‖) :
    D.ordered e s p f t test ≤ R * pathK a b L ^ (p+1) * cost D.gap e s p f t := by
  induction p generalizing R test t with
  | zero =>
    rw [ordered,cost,pow_one,mul_assoc]
    apply (bound _).trans
    apply mul_le_mul_of_nonneg_left _ hr
    exact (h.norm_U hL he hs ht hst (f 0)).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_right _ _)) (discount_pos _ _ _ _).le)
  | succ p ih =>
    let j := f (Fin.last (p+1))
    let f' := fun i : Fin (p+1) => f i.castSucc
    rw [ordered,cost,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hst
    · exact cII (h.cOrdered_inside e hs ht p f' j c) hs ht
    · exact cII (continuousOn_const.mul ((discount_rev_cont (h.cGap j) e ht).mul
        (cost_cont h.cGap e hs p f'))) hs ht
    intro x hx
    have hx' := Icc_subset_Icc hs.1 ht.2 hx
    let d := discount (D.gap j) e t x
    have dp : 0 < d := discount_pos _ _ _ _
    have kp := pathK_pos a b L
    have eq : R * pathK a b L ^ (p+1+1) * (d * cost D.gap e s p f' x) =
        R * (pathK a b L * d) * pathK a b L ^ (p+1) * cost D.gap e s p f' x := by
      rw [pow_succ _ (p+1)]
      ring
    rw [eq]
    refine ih hx' hx.1 f' (c.comp (continuous_const.mul continuous_id))
      (mul_nonneg hr (mul_pos kp dp).le) ?_
    intro Y
    rw [mul_assoc R]
    exact (bound _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (h.norm_UB hL he hx' ht hx.2 j) (norm_nonneg _))) hr)


theorem mass_of_cost (h : D.Bounded a b M L) (hL : 0 < L) (he : 0 < e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (p : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ f : Fin (p+1) → Fin k, changes f → cost D.gap e s p f t ≤ A) :
    D.mass e p t s ≤ countK k a b L ^ (p+1) * A := by
  have hk := pathK_pos a b L
  unfold mass
  apply le_trans (Finset.sum_le_card_nsmul _ _ (pathK a b L ^ (p+1) * A) _)
  · simp only [Finset.card_univ,Fintype.card_pi_const,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,countK,mul_pow,mul_assoc,le_refl]
  intro f _
  split
  · have h' := h.mass_test hL he hs ht hst p f continuous_norm zero_le_one
      (fun Y => le_of_eq (one_mul ‖Y‖).symm)
    rw [one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (bound f ‹_›) (by positivity))
  · exact mul_nonneg (pow_nonneg hk.le _) ha

theorem summable_mass (h : D.Bounded a b M L) (hL : 0 < L) (he : 0 < e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Summable (fun p => D.mass e p t s) := by
  let C := countK k a b L
  apply Summable.of_nonneg_of_le (h.mass_nonneg e hs ht hst) _
    ((Real.summable_pow_div_factorial (C * (t-s))).mul_left C)
  intro p
  have hts := sub_nonneg.mpr hst
  apply (h.mass_of_cost hL he hs ht hst p (by positivity)
    (fun f _ => cost_simplex he hst (fun i x _ => D.gap_nonneg i x) p f)).trans
  dsimp [C]
  rw [pow_succ,mul_pow]
  exact le_of_eq (by ring)

/-- Construction 4.1 including projections, conversion, convergence of the
absolute mass, and equality with the normalized fundamental matrix. -/
theorem series (h : D.Bounded a b M L) (hL : 0 < L) (he : 0 < e) : D.Series a b e := by
  refine ⟨evolves_of_continuous (h.cA e) e, fun i => evolves_of_continuous (h.cIsolated e i) e,
    fun K hK hB s hs t ht i => h.norm_P he.ne' hK hB ⟨hs.1.trans ht.1,ht.2⟩ hs ht.1 i,
    fun s _ t _ x _ i j _ => D.loss_factor e s x t i j,
    fun F => F.conversion_of_continuous (h.cA e) _ _, ?_⟩
  intro s hs t ht
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  exact ⟨h.hasSum_M he.ne' hs ht',h.summable_mass hL he hs ht' ht.1,
    fun p => ⟨h.norm_M e hs ht' ht.1 p,by unfold tail; abel⟩⟩

end Bounded
end Blocks
end ReturnLaws
