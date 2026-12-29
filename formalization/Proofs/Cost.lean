module

public import Statement
public import Proofs.LastJump

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Positive scalar integrals attached to a path -/

variable {k : ℕ} {g : Fin k → ℝ → ℝ} {a b e t s x : ℝ}

theorem discount_product {r : ℝ → ℝ} (h : ContinuousOn r (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    discount r e t x = discount r e t s * discount r e s x :=
  (discount_chain h e ht hs hx).symm

def cost (g : Fin k → ℝ → ℝ) (e s : ℝ) :
    (p : ℕ) → (Fin (p+1) → Fin k) → ℝ → ℝ
  | 0, f, t => discount (g (f 0)) e t s
  | p+1, f, t => ∫ x in s..t, discount (g (f (Fin.last (p+1)))) e t x *
      cost g e s p (fun i => f i.castSucc) x

theorem cost_append (g : Fin k → ℝ → ℝ) (e s t : ℝ)
    {p : ℕ} (f : Fin (p+1) → Fin k) (j : Fin k) :
    cost g e s (p+1) (Blocks.appendLabel f j) t =
      ∫ x in s..t, discount (g j) e t x * cost g e s p f x := by
  rw [cost]
  simp only [Blocks.append_last,Blocks.append_cast]

theorem cost_factor (cg : ∀ i, ContinuousOn (g i) (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (p : ℕ) (f : Fin (p+2) → Fin k) :
    cost g e s (p+1) f t =
      discount (g (f (Fin.last (p+1)))) e t s *
        ∫ x in s..t, discount (g (f (Fin.last (p+1)))) e s x *
          cost g e s p (fun i => f i.castSucc) x := by
  rw [cost,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [← mul_assoc,discount_chain (cg _) e ht hs (uIcc_subset_Icc hs ht hx)]

theorem cost_cont (cg : ∀ i, ContinuousOn (g i) (Icc a b))
    (e : ℝ) (hs : s ∈ Icc a b) (p : ℕ) (f : Fin (p+1) → Fin k) :
    ContinuousOn (cost g e s p f) (Icc a b) := by
  induction p with
  | zero => exact discount_cont (cg (f 0)) e hs
  | succ p ih =>
    let j := f (Fin.last (p+1))
    have cc := (discount_rev_cont (cg j) e hs).mul (ih (fun i => f i.castSucc))
    have ci : ContinuousOn (fun t => ∫ x in s..t, discount (g j) e s x *
        cost g e s p (fun i => f i.castSucc) x) (Icc a b) :=
      fun _ ht => (Volterra.primitive cc hs ht).continuousWithinAt
    exact ((discount_cont (cg j) e hs).mul ci).congr
      (fun _ ht => cost_factor cg e hs ht p f)

theorem cost_nonneg (g : Fin k → ℝ → ℝ) (e : ℝ)
    (hst : s ≤ t) (p : ℕ) (f : Fin (p+1) → Fin k) :
    0 ≤ cost g e s p f t := by
  induction p generalizing t with
  | zero => exact (discount_pos _ _ _ _).le
  | succ p ih =>
    rw [cost]
    exact intervalIntegral.integral_nonneg hst (fun _ hx =>
      mul_nonneg (discount_pos _ _ _ _).le (ih hx.1 _))

theorem cost_simplex (he : 0 < e) (hst : s ≤ t)
    (hg : ∀ i, ∀ x ∈ Icc s t, 0 ≤ g i x) (p : ℕ) (f : Fin (p+1) → Fin k) :
    cost g e s p f t ≤ (t-s)^p / (p.factorial : ℝ) := by
  induction p generalizing t with
  | zero => simpa [cost] using discount_le_one he hst (hg (f 0))
  | succ p ih =>
    rw [cost]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    have est := Volterra.integral_power_bound (s := s) (x := t)
      (f := fun u => discount (g (f (Fin.last (p+1)))) e t u *
        cost g e s p (fun i => f i.castSucc) u) (C := 1 / (p.factorial : ℝ)) (j := p)
    apply le_trans (est _)
    · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, abs_of_nonneg (sub_nonneg.mpr hst)]
      rw [div_mul_eq_div_div]
      exact le_of_eq (by ring)
    intro u hu
    rw [uIcc_of_le hst] at hu
    have h := discount_le_one he hu.2
      (fun x hx => hg (f (Fin.last (p+1))) x ⟨hu.1.trans hx.1,hx.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (discount_pos _ _ _ _).le
      (cost_nonneg g e hu.1 _ _)),abs_of_nonneg (sub_nonneg.mpr hu.1),div_mul_eq_mul_div,one_mul]
    exact (mul_le_of_le_one_left (cost_nonneg g e hu.1 _ _) h).trans
      (ih hu.1 (fun i x hx => hg i x ⟨hx.1,hx.2.trans hu.2⟩) _)

end ReturnLaws
