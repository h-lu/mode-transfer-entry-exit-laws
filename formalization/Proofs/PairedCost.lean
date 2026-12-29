module

public import Statement
public import Proofs.Triangle
public import Proofs.Absolute

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Odd-time integration with even times fixed -/

variable {k : ℕ} {g : Fin k → ℝ → ℝ} {a b s t e A B : ℝ}

theorem simplex_integral {c : ℝ → ℝ} (hst : s ≤ t) (hc : ContinuousOn c (Icc s t))
    (m : ℕ) (hle : ∀ x ∈ Icc s t, c x ≤ A * (x-s)^m / m.factorial) :
    (∫ x in s..t, c x) ≤ A * (t-s)^(m+1) / (m+1).factorial := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hst (hc.intervalIntegrable_of_Icc hst)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hle
  apply h.trans
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y => y^m),integral_pow,
    sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,div_mul_eq_div_div]
  exact le_of_eq (by ring)

def switchBound (g : Fin k → ℝ → ℝ) (a b e A : ℝ) :=
  ∀ i j, i ≠ j → OnPairs a b fun s t =>
    (∫ x in s..t, discount (g j) e t x * discount (g i) e x s) ≤ A

theorem paired_step (cg : ∀ i, ContinuousOn (g i) (Icc a b))
    (ha : switchBound g a b e A) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (p : ℕ) (f : Fin (p+3) → Fin k) (hf : Blocks.changes f) :
    cost g e s (p+2) f t ≤
      A * ∫ x in s..t, cost g e s p (fun i => f i.castSucc.castSucc) x := by
  let j := f (Fin.last (p+2))
  let i := f (Fin.last (p+1)).castSucc
  let f' := fun u : Fin (p+1) => f u.castSucc.castSucc
  have hij : i ≠ j := ((Blocks.changes_iff f).mp hf).2.symm
  have sub := Icc_subset_Icc hs.1 ht.2
  simp only [cost]
  apply discount_triangle_bound e ht.1 ((cg i).mono sub)
    ((discount_rev_cont (cg j) e ⟨hs.1.trans ht.1,ht.2⟩).mono sub)
    ((cost_cont cg e hs p f').mono sub) (fun _ hx => cost_nonneg g e hx.1 p f')
  exact fun y hy => ha i j hij y (sub hy) t ⟨hy.2,ht.2⟩

theorem paired_cost (cg : ∀ i, ContinuousOn (g i) (Icc a b))
    (hg : ∀ i, ∀ x ∈ Icc a b, 0 ≤ g i x) (he : 0 < e) (hn : 0 ≤ A)
    (ha : switchBound g a b e A) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (p : ℕ) (f : Fin (p+1) → Fin k) (hf : Blocks.changes f) :
    cost g e s p f t ≤ A^((p+1)/2) * (t-s)^(p/2) / (p/2).factorial := by
  induction p using Nat.twoStepInduction generalizing t with
  | zero =>
    simpa [cost] using discount_le_one he ht.1
      (fun x hx => hg (f 0) x (Icc_subset_Icc hs.1 ht.2 hx))
  | one =>
    have h := ha (f 0) (f (Fin.last 1)) ((Blocks.changes_iff f).mp hf).2.symm s hs t ht
    simpa [cost] using h
  | more p ih _ =>
    have hf' := (Blocks.changes_iff _).mp ((Blocks.changes_iff f).mp hf).1
    apply (paired_step cg ha hs ht p f hf).trans
    rw [show (p+2+1)/2 = (p+1)/2+1 by omega, Nat.add_div_right p (by decide : 0 < 2),
      pow_succ',mul_assoc,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hn
    apply simplex_integral ht.1
      ((cost_cont cg e hs p _).mono (Icc_subset_Icc hs.1 ht.2))
    exact fun x hx => ih ⟨hx.1,hx.2.trans ht.2⟩ _ hf'.1


def rateGap (r : Fin k → ℝ → ℝ) (i : Fin k) (x : ℝ) :=
  sSup (Set.range fun j => r j x) - r i x

theorem two_labels (hk : 2 ≤ k) : ∃ i j : Fin k, i ≠ j :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem pairWidth_le (hk : 2 ≤ k) {r : Fin k → ℝ → ℝ}
    (h : ∀ i j, i ≠ j → width a b e (rateGap r i + rateGap r j) ≤ A) :
    pairWidth a b e r ≤ A := by
  obtain ⟨i,j,hij⟩ := two_labels hk
  refine csSup_le ⟨_,i,j,hij,rfl⟩ ?_
  rintro _ ⟨u,v,huv,rfl⟩
  exact h u v huv

theorem le_pairWidth (hab : a ≤ b) (he : 0 ≤ e) (r : Fin k → ℝ → ℝ)
    {i j : Fin k} (hij : i ≠ j) :
    width a b e (rateGap r i + rateGap r j) ≤ pairWidth a b e r := by
  refine le_csSup ?_ ⟨i,j,hij,rfl⟩
  refine ⟨b-a,?_⟩
  rintro _ ⟨u,v,_,rfl⟩
  exact width_len hab he _

theorem pairWidth_nonneg (hk : 2 ≤ k) (hab : a ≤ b) (he : 0 ≤ e) (r : Fin k → ℝ → ℝ) :
    0 ≤ pairWidth a b e r := by
  obtain ⟨i,j,hij⟩ := two_labels hk
  exact (width_nonneg hab he _).trans (le_pairWidth hab he r hij)

namespace Blocks
variable {n : ℕ} {D : Blocks n k} {M L : ℝ}

def manyK (k : ℕ) (a b L : ℝ) :=
  countK k a b L * (max (4 * Real.exp (1/2)) 1 * max (b-a) 1)

theorem manyK_pos (hk : 0 < k) (a b L : ℝ) : 0 < manyK k a b L :=
  mul_pos (countK_pos hk _ _ _) (mul_pos (zero_lt_one.trans_le (le_max_right _ _))
    (zero_lt_one.trans_le (le_max_right _ _)))

namespace Bounded

theorem pairWidth_pos (h : D.Bounded a b M L) (hk : 2 ≤ k) (hab : a < b) (he : 0 < e) :
    0 < pairWidth a b e D.rate := by
  obtain ⟨i,j,hij⟩ := two_labels hk
  exact (width_pos hab he ((h.cGap i).add (h.cGap j)) (fun x _ =>
    add_nonneg (D.gap_nonneg i x) (D.gap_nonneg j x))).trans_le (le_pairWidth hab.le he.le _ hij)

theorem switch_le (h : D.Bounded a b M L) (hk : 2 ≤ k) (hab : a < b) (he : 0 < e) :
    switchBound D.gap a b e (4 * Real.exp (1/2) * pairWidth a b e D.rate) :=
  fun i j hij _ hs _ ht => switch_integral (h.cGap i) (fun _ _ => D.gap_nonneg _ _)
    (h.cGap j) (fun _ _ => D.gap_nonneg _ _) he hs ht (h.pairWidth_pos hk hab he)
    (le_pairWidth hab.le he.le D.rate hij)


theorem paired_mass (h : D.Bounded a b M L) (hk : 2 ≤ k) (hab : a < b)
    (hL : 0 < L) (he : 0 < e) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (p : ℕ) :
    D.mass e p t s ≤ manyK k a b L ^ (p+1) * pairWidth a b e D.rate ^ ((p+1)/2) /
      (p/2).factorial := by
  have hp := h.pairWidth_pos hk hab he
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
  have hd := sub_nonneg.mpr ht.1
  have hc := countK_pos h.1 a b L
  apply (h.mass_of_cost hL he hs ht' ht.1 p _
    (fun f hf => paired_cost h.cGap (fun _ _ _ => D.gap_nonneg _ _) he (by positivity)
      (h.switch_le hk hab he) hs ht p f hf)).trans
  · rw [manyK,mul_pow (countK _ _ _ _),mul_pow (max _ _),mul_pow (4 * Real.exp (1/2))]
    have h1 : (4 * Real.exp (1/2)) ^ ((p+1)/2) ≤ (max (4 * Real.exp (1/2)) 1) ^ (p+1) :=
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (by omega))
    have h2 : (t-s)^(p/2) ≤ (max (b-a) 1) ^ (p+1) :=
      (pow_le_pow_left₀ hd ((sub_le_sub ht.2 hs.1).trans (le_max_left _ _)) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (by omega))
    rw [← mul_div_assoc,mul_right_comm ((4 * Real.exp (1/2)) ^ _),← mul_assoc]
    gcongr
  · positivity

theorem many_upper (h : D.Bounded a b M L) (hk : 2 ≤ k) (hab : a < b)
    (hL : 0 < L) (he : 0 < e) :
    D.Series a b e ∧ OnPairs a b fun s t => ∀ p : ℕ,
      ‖D.M e p t s‖ ≤ manyK k a b L ^ (p+1) * pairWidth a b e D.rate ^ ((p+1)/2) /
        (p/2).factorial :=
  ⟨h.series hL he,fun _ hs _ ht p =>
    (h.norm_M e hs ⟨hs.1.trans ht.1,ht.2⟩ ht.1 _).trans (h.paired_mass hk hab hL he hs ht p)⟩

end Bounded
end Blocks
end ReturnLaws
