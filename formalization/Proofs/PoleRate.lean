module

public import Statement
public import Proofs.PoleCycle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Evaluation of the transport derivative for a homogeneous cyclic chain -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

def rate (g D : Fin k → ℂ) : ℂ :=
  (∑ i, (xi i:ℂ)*D i) + (∑ i, mass g i * D i)/2

def change (d : Fin k → ℝ) (z w : ℂ) (t : ℝ) (i : Fin k) : ℂ :=
  (w - d i) / gap d z t i

theorem flat {c : ℂ} (hr : res g ≠ 0)
    (hs : ∑ i, D i = 0) (hf : ∀ i, z*D i = 1 + c*(g i)⁻¹) (i : Fin k) :
    z * D i = 1 - (k:ℂ)*mass g i := by
  have he := congrArg (fun u => z*u) hs
  rw [Finset.mul_sum,mul_zero] at he
  simp only [hf,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum] at he
  have hu : c = -(k:ℂ) / res g := (eq_div_iff hr).mpr (eq_neg_of_add_eq_zero_right he)
  rw [hf,hu,mass]; ring

theorem change_eq (hg : ∀ i, gap d z t i ≠ 0) (i : Fin k) :
    (t:ℂ)*change d z w t i = 1 + (t*w-z)*(gap d z t i)⁻¹ := by
  unfold change
  field_simp [hg i]
  simp only [gap,Complex.ofReal_mul]
  ring

theorem rate_identity (hlo : lo.val = 0) (hr : res g ≠ 0)
    (hD : ∀ i, Z (finRotate k i) - Z i = D i)
    (hH : ∀ i, z * D i = 1 - (k:ℂ)*mass g i) :
    rate g D = Z lo - ∑ i, mass g i * Z i := by
  have ht := telescope (Z := fun i => Z i - Z lo) hlo (sub_self _) (fun i => by
    simp only [sub_sub_sub_cancel_right,hD]) hH
  simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.sum_div,mass_sum hr,one_mul] at ht
  unfold rate
  linear_combination ht

theorem gap_rate (hlo : lo.val = 0) (hg : ∀ i, gap d z t i ≠ 0)
    (hr : res (gap d z t) ≠ 0)
    (hD : ∀ i, Z (finRotate k i) - Z i = change d z w t i) :
    rate (gap d z t) (change d z w t) = Z lo - ∑ i, mass (gap d z t) i * Z i := by
  have hs : ∑ i, change d z w t i = 0 := by
    simp only [← hD]; exact cycle_sum Z
  exact rate_identity hlo hr hD (flat hr hs (change_eq hg))

end Pole
end ReturnLaws
