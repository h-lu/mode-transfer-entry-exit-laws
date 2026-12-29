module

public import Statement
public import Proofs.Comparison
public import Proofs.Volterra

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scalar bounds on both sides of a stable equation -/

variable {a b e K : ℝ} {f g : ℝ → ℝ}

theorem upper_damped (he : 0 < e) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (ha : f a ≤ K)
    (hd : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧
      e*p ≤ -g x * f x + g x * K) :
    f b ≤ K := by
  let A := fun x => ∫ s in a..x, -g s / e
  have h := exp_compare (f := fun x => f x-K) (g := A) hab
  have h' : f b - K ≤ (f a - K) * Real.exp (A b - A a) := by
    apply h
    intro x hx
    obtain ⟨p,hp,hb⟩ := hd x hx
    refine ⟨_,_,hp.sub_const _,Volterra.primitive (hg.neg.div_const e)
      (left_mem_Icc.mpr hab) hx,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith only [hb]
  exact sub_nonpos.mp (h'.trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ha) (Real.exp_pos _).le))

theorem abs_damped (he : 0 < e) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (ha : |f a| ≤ K)
    (hd : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧
      |e*p + g x * f x| ≤ g x * K) :
    |f b| ≤ K := by
  rw [abs_le] at ha ⊢
  constructor
  · apply neg_le.mp
    apply upper_damped (f := fun x => -f x) he hab hg (neg_le.mp ha.1)
    intro x hx
    obtain ⟨p,hp,hb⟩ := hd x hx
    exact ⟨_,hp.neg,by linarith only [(abs_le.mp hb).1]⟩
  · apply upper_damped he hab hg ha.2
    intro x hx
    obtain ⟨p,hp,hb⟩ := hd x hx
    exact ⟨_,hp,by linarith only [(abs_le.mp hb).2]⟩

end ReturnLaws
