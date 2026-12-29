module

public import Statement
public import Proofs.StableRobust
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Products of positive scales with a one-sided logarithmic derivative bound -/

theorem strict_of_improve {w : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn w (Icc a b)) (ha : 0 < w a)
    (h : ∀ t ∈ Icc a b, (∀ x ∈ Icc a t, 0 ≤ w x) → 0 < w t) :
    ∀ t ∈ Icc a b, 0 < w t := by
  intro t ht
  by_contra! hn
  obtain ⟨s,hs,he,hl⟩ := first_equality ht.1 (hc.neg.mono (Icc_subset_Icc_right ht.2))
    (neg_lt_zero.mpr ha) (neg_nonneg.mpr hn)
  have hz : w s = 0 := neg_eq_zero.mp he
  refine hz.not_gt (h _ ⟨hs.1.le,hs.2.trans ht.2⟩ ?_)
  intro x hx
  rcases hx.2.eq_or_lt with rfl|ht'
  · exact hz.ge
  exact (neg_lt_zero.mp (hl _ ⟨hx.1,ht'⟩)).le

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B A : ℝ → Op n} {f g : ℝ → Vec n} {W U : ℝ → ℝ}
    {a b s t x y r d e C K H L M : ℝ}
variable {p : ℕ}

def LowerSlope (W : ℝ → ℝ) (x e r : ℝ) :=
  0 ≤ W x ∧ ∃ u, HasDerivAt W u x ∧ -r*W x ≤ e*u

namespace LowerSlope
variable (h : LowerSlope W x e r)
include h

theorem mono (hle : r ≤ L) : LowerSlope W x e L := by
  obtain ⟨h₀,u,hu,h₁⟩ := h
  exact ⟨h₀,u,hu,(mul_le_mul_of_nonneg_right (neg_le_neg hle) h₀).trans h₁⟩

theorem mul (hg : LowerSlope U x e L) :
    LowerSlope (fun y => W y * U y) x e (r + L) := by
  obtain ⟨hp,u,hu,hr⟩ := h
  obtain ⟨hq,v,hv,hl⟩ := hg
  refine ⟨mul_nonneg hp hq,_,hu.fun_mul hv,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hr hq,mul_le_mul_of_nonneg_right hl hp]

theorem pow (p : ℕ) : LowerSlope (fun y => W y^p) x e (p*r) := by
  induction p with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨zero_le_one,0,hasDerivAt_const _ _,by simp⟩
  | succ p ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

omit h in
theorem positive (hs : ∀ x ∈ Icc a b, LowerSlope W x e r)
    (he : 0 < e) (ha : 0 < W a) (hx : x ∈ Icc a b) : 0 < W x := by
  have hh := oriented_exp (g := fun t => -(W t)) (ξ := r) (abs_one : |(1:ℝ)| = 1) he
    (a := a) (b := b) ?_ (left_mem_Icc.mpr (hx.1.trans hx.2)) hx (by simpa using hx.1)
  · rw [neg_mul,neg_le_neg_iff] at hh
    exact (mul_pos ha (Real.exp_pos _)).trans_le hh
  intro t ht
  obtain ⟨_,u,hu,hr⟩ := hs t ht
  exact ⟨_,hu.neg.hasDerivWithinAt,by linarith only [hr]⟩

end LowerSlope


def budget (K : ℝ) (p : ℕ) := decay K / ((p:ℝ)+1)

theorem budget_pos (hk : 0 < K) (p : ℕ) : 0 < budget K p :=
  div_pos (decay_pos hk) (by positivity)

theorem budget_mul (K : ℝ) (p : ℕ) :
    ((p:ℝ)+1) * budget K p = decay K := by
  rw [budget,mul_div_cancel₀ _ (by positivity : (p:ℝ)+1 ≠ 0)]

theorem guard_of_lower (he : 0 < e) (ha : 0 < W a)
    (hw : ∀ t ∈ Icc a b, LowerSlope W t e (decay K)) : Guard W a b e K := by
  refine ⟨fun _ hx => LowerSlope.positive hw he ha hx,?_⟩
  intro x hx
  obtain ⟨h₀,u,hu,h₁⟩ := hw _ hx
  exact ⟨h₀,u,hu.hasDerivWithinAt,by rw [mul_one]; exact h₁⟩

theorem guard_pow (he : 0 < e) (ha : 0 < W a)
    (hw : ∀ t ∈ Icc a b, LowerSlope W t e (budget K p)) :
    Guard (fun x => W x^(p+1)) a b e K := by
  refine guard_of_lower he (pow_pos ha _) ?_
  intro x hx
  simpa only [Nat.cast_succ,budget_mul] using (hw x hx).pow (p+1)

theorem guard_cross (he : 0 < e) (ha : 0 < W a) (ha' : 0 < U a)
    (hw : ∀ t ∈ Icc a b, LowerSlope W t e (budget K p))
    (hu : ∀ t ∈ Icc a b, LowerSlope U t e (budget K p)) :
    Guard (fun x => W x^p * U x) a b e K := by
  refine guard_of_lower he (mul_pos (pow_pos ha _) ha') ?_
  intro x hx
  apply (((hw _ hx).pow p).mul (hu _ hx)).mono
  exact le_of_eq (by rw [← add_one_mul,budget_mul])

end Lyapunov
end ReturnLaws
