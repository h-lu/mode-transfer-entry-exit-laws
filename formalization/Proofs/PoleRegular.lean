module

public import Statement
public import Proofs.PoleRemainder
public import Proofs.PoleLog
public import Proofs.TurningComplex

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Continuous normalization and slit-plane estimates at the two real turns -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

open Complex Turning

def regular (g : Fin k → ℂ) (z : ℂ) :=
  if z = 0 then ∑ i, (g i)⁻¹ ^ 2 else -res g/z

theorem regular_eq (g : Fin k → ℂ) (hz : z ≠ 0) : regular g z = -res g/z :=
  ite_eq_right hz

theorem regular_cont {S : Set ℝ} {g : ℝ → Fin k → ℂ} {q : ℝ → ℂ}
    (hc : ∀ i, ContinuousOn (fun x => g x i) S) (hq : ContinuousOn q S)
    (hg : ∀ x ∈ S, ∀ i, g x i ≠ 0) (hr : ∀ x ∈ S, q x = 0 → res (g x) = 0)
    (hp : ∀ x ∈ S, (∏ i, (g x i - 2*q x)) = ∏ i, g x i) :
    ContinuousOn (fun x => regular (g x) (q x)) S := by
  obtain ⟨P,hP,h0,he⟩ := regularizer k
  have hi : ContinuousOn (fun x i => (g x i)⁻¹) S :=
    continuousOn_pi.mpr fun i => (hc i).inv₀ fun x hx => hg x hx i
  apply (hP.comp_continuousOn (hq.prodMk hi)).congr
  intro x hx
  by_cases hn : q x = 0
  · simp only [regular,Function.comp_apply,hn,ite_true]
    exact (h0 _ (hr x hx hn)).symm
  dsimp only; rw [regular_eq _ hn]
  exact (he _ _ (hg x hx) hn (hp x hx)).symm

theorem regular_zero (hk : 0 < k) (hg : ∀ i, g i ≠ 0) (he : ∀ i, (g i).im = 0) :
    0 < (regular g 0).re := by
  simp only [regular,ite_true,Complex.re_sum]
  apply Finset.sum_pos _ ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  intro i _
  have h : ((g i)⁻¹).im = 0 := by simp [inv_im,he]
  have hn : ((g i)⁻¹).re ≠ 0 := fun he' => inv_ne_zero (hg i) (Complex.ext he' h)
  rw [sq,mul_re,h,zero_mul,sub_zero]
  exact mul_self_pos.mpr hn

theorem regular_inside (hk : 0 < k) (hx : x < 0) (hi : ∀ i, 0 < (g i).im) :
    0 < (regular g (upper x)).re := by
  have hs : (res g).im < 0 := by
    rw [res,Complex.im_sum]
    apply Finset.sum_neg _ ⟨⟨0,hk⟩,Finset.mem_univ _⟩
    intro i _
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hi i)) (normSq_pos.mpr (by
      intro he; simpa [he] using hi i))
  rw [regular_eq _ (upper_ne hx.ne),div_re,neg_re,neg_im,upper_re,upper_im,
    Real.sqrt_eq_zero_of_nonpos hx.le,mul_zero,zero_div,zero_add]
  exact div_pos (mul_pos (neg_pos.mpr hs) (Real.sqrt_pos.mpr (neg_pos.mpr hx)))
    (normSq_pos.mpr (upper_ne hx.ne))

theorem regular_outside (hx : 0 < x) (hn : (res g).re < 0) (hi : (res g).im = 0) :
    0 < (regular g (upper x)).re ∧ (regular g (upper x)).im = 0 := by
  rw [regular_eq _ (upper_ne hx.ne'),upper_positive hx.le,div_ofReal_re,div_ofReal_im,
    neg_re,neg_im,hi,neg_zero,zero_div]
  exact ⟨div_pos (neg_pos.mpr hn) (Real.sqrt_pos.mpr hx),rfl⟩

end Pole
end ReturnLaws
