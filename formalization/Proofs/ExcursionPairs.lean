module

public import Statement
public import Proofs.Area

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Lower bounds by adjoining one or two switches after a cut -/

namespace Excursion
variable {g : ℝ → ℝ} {a b s u t e : ℝ}

theorem amp_last (cg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (ht : t ∈ Icc u b) (p : ℕ) :
    fromLeft g e u t * amp g e s p 0 u ≤ amp g e s (p+1) 1 t := by
  have ht' : t ∈ Icc a b := ⟨hs.1.trans (hu.1.trans ht.1),ht.2⟩
  have c := (discount_rev_cont cg e ht').mul (amp_cont cg e hs p 0)
  have cc := c.mono (Icc_subset_Icc hs.1 ht.2)
  rw [finish_one,fromLeft,← intervalIntegral.integral_mul_const]
  apply le_trans _ (integral_subinterval cc
    (fun _ hx => mul_nonneg (discount_pos _ _ _ _).le (amp_nonneg g e hx.1 _ _))
    le_rfl hu.1 ht.1 le_rfl le_rfl)
  have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1,hu.2⟩
  apply intervalIntegral.integral_mono_on ht.1
    ((cII (discount_rev_cont cg e ht') hu' ht').mul_const _) (cII c hu' ht')
  intro x hx
  exact mul_le_mul_of_nonneg_left
    (amp_mono cg e hs p hu ⟨hu.1.trans hx.1,hx.2.trans ht.2⟩ hx.1)
    (discount_pos _ _ _ _).le

theorem amp_pair (cg : ContinuousOn g (Icc a b)) (e : ℝ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc s b) (ht : t ∈ Icc u b) (p : ℕ) :
    area u t e g * amp g e s p 0 u ≤ amp g e s (p+2) 0 t := by
  have ht' : t ∈ Icc a b := ⟨hs.1.trans (hu.1.trans ht.1),ht.2⟩
  have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1,hu.2⟩
  have cu := cg.mono (Icc_subset_Icc hu'.1 ht.2)
  have cc := amp_cont cg e hs (p+1) 1
  rw [area_left cu e ht.1,← intervalIntegral.integral_mul_const,finish_zero]
  apply le_trans _ (integral_subinterval (cc.mono (Icc_subset_Icc hs.1 ht.2))
    (fun _ hx => amp_nonneg g e hx.1 _ _) le_rfl hu.1 ht.1 le_rfl le_rfl)
  apply intervalIntegral.integral_mono_on ht.1
    (((fromLeft_cont cu e ht.1).intervalIntegrable_of_Icc ht.1).mul_const _) (cII cc hu' ht')
  exact fun x hx => amp_last cg e hs hu ⟨hx.1,hx.2.trans ht.2⟩ p

theorem amp_start (g : ℝ → ℝ) (e s t : ℝ) : amp g e s 1 0 t = toRight g e t s := by
  rw [finish_zero]
  rfl

theorem amp_end (g : ℝ → ℝ) (e s t : ℝ) : amp g e s 1 1 t = fromLeft g e s t := by
  rw [finish_one]
  simp only [amp_zero,mul_one,fromLeft]

theorem width_congr (hab : a ≤ b) (he : 0 ≤ e) {f : ℝ → ℝ} (h : EqOn f g (Icc a b)) :
    width a b e f = width a b e g := by
  have eq (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc s b) :
      (∫ x in s..t, f x) = (∫ x in s..t, g x) :=
    intervalIntegral.integral_congr (h.mono (uIcc_subset_Icc hs ⟨hs.1.trans ht.1,ht.2⟩))
  exact le_antisymm
    (width_le hab he (fun s hs t ht hm => le_width hs ht ((eq s hs t ht).symm.trans_le hm)))
    (width_le hab he (fun s hs t ht hm => le_width hs ht ((eq s hs t ht).trans_le hm)))

theorem pair_width (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (hab : a ≤ b) (he : 0 ≤ e) :
    pairWidth a b e (excursion g).rate = width a b e g := by
  apply le_antisymm
  · exact pairWidth_le le_rfl (fun _ _ hij => (width_congr hab he (gap_sum hg hij)).le)
  · have h := le_pairWidth hab he (excursion g).rate (by decide : (0 : Fin 2) ≠ 1)
    exact (width_congr hab he (gap_sum hg (by decide : (0 : Fin 2) ≠ 1))).symm.le.trans h

end Excursion
end ReturnLaws
