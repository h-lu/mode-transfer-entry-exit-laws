module

public import Statement
public import Proofs.Evolution
public import Proofs.AiryAverage

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## An exact variation formula for normalized evolutions -/

set_option synthInstance.maxHeartbeats 180000
namespace Propagator
variable {n : ℕ} {A B : ℝ → Op n} {e a b c x y t s r C D K L M R H : ℝ}
  {g w : ℝ → ℝ}



theorem forward_cont (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (e : ℝ) (hs : s ∈ Icc a b) :
    ContinuousOn (fun t => normEvol A g e t s) (Icc a b) :=
  (discount_cont hg e hs).smul ((evolves_of_continuous hA e).cont hs)

theorem reverse_cont (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (e : ℝ) (ht : t ∈ Icc a b) :
    ContinuousOn (fun s => normEvol A g e t s) (Icc a b) :=
  (discount_rev_cont hg e ht).smul (evol_reverse_cont hA e ht)

theorem combine (A B X Y : Op n) (c d z : ℝ) :
    (c*d) • (- (z • (X * B)) * Y + X * (z • (A * Y))) =
      (c • X) * (z • (A-B)) * (d • Y) := by
  rw [op_neg_mul,op_smul_mul,op_mul_smul,neg_add_eq_sub,← smul_sub z (X * (A * Y)) (X * B * Y),
    ← mul_assoc,← sub_mul,← mul_sub,op_smul_mul,op_mul_smul,op_smul_mul,op_mul_smul,
    op_smul_mul,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem differentiate {X Y : ℝ → Op n} {U V : Op n} (c d z : ℝ)
    (hX : HasDerivWithinAt X (-(z • (X x * V))) (Icc a b) x)
    (hY : HasDerivWithinAt Y (z • (U * Y x)) (Icc a b) x) :
    HasDerivWithinAt (fun t => (c*d) • (X t * Y t))
      ((c • X x) * (z • (U-V)) * (d • Y x)) (Icc a b) x :=
  ((hX.fun_mul hY).const_smul (c*d)).congr_deriv (combine _ _ _ _ _ _ _)

/-- Variation of the generator, keeping the same scalar normalization. -/
theorem variation (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (e : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    normEvol A g e t s - normEvol B g e t s =
    ∫ r in s..t, normEvol B g e t r * ((1/e) • (A r - B r)) * normEvol A g e r s := by
  have ha := evolves_of_continuous hA e
  have hb := evolves_of_continuous hB e
  let F := fun r => discount g e t s • (evol B e t r * evol A e r s)
  let V := fun r => normEvol B g e t r * ((1/e) • (A r - B r)) * normEvol A g e r s
  have hv : ContinuousOn V (Icc a b) :=
    ((reverse_cont hB hg e ht).mul ((hA.sub hB).const_smul (1/e))).mul (forward_cont hA hg e hs)
  have hd (r) (hr : r ∈ Icc a b) : HasDerivWithinAt F (V r) (Icc a b) r := by
    unfold F V
    rw [← discount_chain hg e ht hr hs]
    exact differentiate (discount g e t r) (discount g e r s) (1/e)
      (evol_reverse hB e hr ht) (ha.forward hr hs)
  change _ = ∫ r in s..t, V r
  have hvv := Airy.interval_delta hv hd hs ht
  unfold F at hvv
  rw [hb.self ht,ha.self hs,one_mul,mul_one] at hvv
  exact hvv.symm
end Propagator
end ReturnLaws
