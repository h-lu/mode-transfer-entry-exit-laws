module

public import Statement
public import Proofs.Leaders

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Increment of a path integral on one leader piece -/

variable {k : ℕ} {g : Fin k → ℝ → ℝ} {a b s u v e A B : ℝ}

theorem discount_le_discount {f r : ℝ → ℝ}
    (cf : ContinuousOn f (Icc u v)) (cr : ContinuousOn r (Icc u v))
    (he : 0 < e) (huv : u ≤ v) (hle : ∀ x ∈ Icc u v, f x ≤ r x) :
    discount r e v u ≤ discount f e v u := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (intervalIntegral.integral_mono_on huv
    (cf.intervalIntegrable_of_Icc huv) (cr.intervalIntegrable_of_Icc huv) hle)) he.le

theorem cost_cut (cg : ∀ i, ContinuousOn (g i) (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (p : ℕ)
    (f : Fin (p+2) → Fin k) :
    cost g e s (p+1) f v =
      discount (g (f (Fin.last (p+1)))) e v u * cost g e s (p+1) f u +
        ∫ x in u..v, discount (g (f (Fin.last (p+1)))) e v x *
          cost g e s p (fun i => f i.castSucc) x := by
  have c : ContinuousOn (fun x => discount (g (f (Fin.last (p+1)))) e v x *
      cost g e s p (fun i => f i.castSucc) x) (Icc a b) := (discount_rev_cont (cg (f (Fin.last (p+1)))) e hv).mul
    (cost_cont cg e hs p (fun i => f i.castSucc))
  rw [cost,cost,← integral_cut c hs hu hv]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc,discount_chain (cg _) e hv hu (uIcc_subset_Icc hs hu hx)]

theorem cost_increment (cg : ∀ i, ContinuousOn (g i) (Icc a b))
    (hg : ∀ i x, 0 ≤ g i x) (he : 0 < e)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (hv : v ∈ Icc u b) (p : ℕ)
    (f : Fin (p+2) → Fin k) :
    cost g e s (p+1) f v ≤ cost g e s (p+1) f u +
      ∫ x in u..v, discount (g (f (Fin.last (p+1)))) e v x *
        cost g e s p (fun i => f i.castSucc) x := by
  rw [cost_cut cg e hs ⟨hs.1.trans hu.1,hu.2⟩ ⟨hs.1.trans (hu.1.trans hv.1),hv.2⟩]
  gcongr
  exact mul_le_of_le_one_left (cost_nonneg g e hu.1 _ _)
    (discount_le_one he hv.1 (fun _ _ => hg _ _))

theorem cost_forced (cg : ∀ i, ContinuousOn (g i) (Icc a b))
    (e : ℝ) (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (hv : v ∈ Icc u b) (p : ℕ)
    (f : Fin (p+2) → Fin k)
    (hb : ∀ x ∈ Icc u v, cost g e s p (fun i => f i.castSucc) x ≤ B) :
    cost g e s (p+1) f v ≤
      discount (g (f (Fin.last (p+1)))) e v u * cost g e s (p+1) f u +
        fromLeft (g (f (Fin.last (p+1)))) e u v * B := by
  have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1,hu.2⟩
  have hv' : v ∈ Icc a b := ⟨hu'.1.trans hv.1,hv.2⟩
  rw [cost_cut cg e hs hu' hv',fromLeft,← intervalIntegral.integral_mul_const]
  apply add_le_add le_rfl
  have cd := discount_rev_cont (cg (f (Fin.last (p+1)))) e hv'
  exact intervalIntegral.integral_mono_on hv.1
    (cII (cd.mul (cost_cont cg e hs p (fun i => f i.castSucc))) hu' hv')
    ((cII cd hu' hv').mul_const _)
    (fun x hx => mul_le_mul_of_nonneg_left (hb x hx) (discount_pos _ _ _ _).le)


theorem cost_bridge (cg : ∀ i, ContinuousOn (g i) (Icc a b))
    (e : ℝ) (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (hv : v ∈ Icc u b) (p : ℕ)
    (f : Fin (p+1) → Fin k) (ha : cost g e s p f u ≤ A) (hB : 0 ≤ B)
    (hb : ∀ (q : ℕ) (h : p = q+1), ∀ x ∈ Icc u v,
      cost g e s q (fun i => f (Fin.cast (by omega) i.castSucc)) x ≤ B) :
    cost g e s p f v ≤
      discount (g (f (Fin.last p))) e v u * A + fromLeft (g (f (Fin.last p))) e u v * B := by
  cases p with
  | zero =>
    have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1,hu.2⟩
    have hv' : v ∈ Icc a b := ⟨hu'.1.trans hv.1,hv.2⟩
    apply le_add_of_le_of_nonneg _ (mul_nonneg (fromLeft_nonneg _ _ hv.1) hB)
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (discount_pos _ _ _ _).le)
    exact (discount_chain (cg (f 0)) e hv' hu' hs).symm.le
  | succ q =>
    apply (cost_forced cg e hs hu hv q f (hb q rfl)).trans
    exact add_le_add (mul_le_mul_of_nonneg_left ha (discount_pos _ _ _ _).le) le_rfl

theorem discount_envelope {r z : ℝ → ℝ}
    (cr : ContinuousOn r (Icc u v)) (cz : ContinuousOn z (Icc u v))
    (he : 0 < e) (huv : u ≤ v) (hle : ∀ x ∈ Icc u v, r x ≤ z x) :
    fromLeft z e u v ≤ fromLeft r e u v := by
  have hv := right_mem_Icc.mpr huv
  apply intervalIntegral.integral_mono_on huv
    ((discount_rev_cont cz e hv).intervalIntegrable_of_Icc huv)
    ((discount_rev_cont cr e hv).intervalIntegrable_of_Icc huv)
  intro x hx
  have sub := Icc_subset_Icc hx.1 (le_refl v)
  exact discount_le_discount (cr.mono sub) (cz.mono sub) he hx.2 (fun _ hy => hle _ (sub hy))

theorem integrated_bridge {r c : ℝ → ℝ} (cr : ContinuousOn r (Icc u v))
    (cc : ContinuousOn c (Icc u v)) (e : ℝ) (huv : u ≤ v)
    (h : ∀ x ∈ Icc u v, c x ≤ discount r e x u * A + fromLeft r e u x * B) :
    (∫ x in u..v, c x) ≤ toRight r e v u * A + area u v e r * B := by
  have cd := discount_cont cr e (left_mem_Icc.mpr huv)
  rw [area_left cr e huv,toRight,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add ((cd.intervalIntegrable_of_Icc huv).mul_const _)
      (((fromLeft_cont cr e huv).intervalIntegrable_of_Icc huv).mul_const _)]
  exact intervalIntegral.integral_mono_on huv (cc.intervalIntegrable_of_Icc huv)
    (((cd.mul continuousOn_const).add ((fromLeft_cont cr e huv).mul continuousOn_const)).intervalIntegrable_of_Icc huv) h

end ReturnLaws
