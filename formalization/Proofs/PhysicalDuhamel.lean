module

public import Statement
public import Proofs.PhysicalBasis
public import Proofs.PhysicalPolynomial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Residual comparison with the fixed polynomial reduction order -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

namespace OrderData
variable (H : G.OrderData J a b e C)
include H

theorem moved_cont : ContinuousOn (G.movedMatrix J e) (Icc a b) := by
  intro x hx
  exact ((H.regular x hx).full_smooth.continuousAt.comp (x := x)
    (f := fun y => (0,e,y)) (by fun_prop)).continuousWithinAt

theorem equation (hx : x ∈ Icc a b) :
    e • deriv (G.movingBasis J e) x + G.movingBasis J e x * G.movedMatrix J e x =
      G.A 0 e x * G.movingBasis J e x + (0:ℝ) • G.movingBasis J e x := by
  have hi := (inversePair_iff.mpr (H.regular x hx).invertible).1
  unfold movingBasis movedMatrix transformed full moved frameAt
  unfold frameAt at hi
  rw [← mul_assoc,hi,one_mul,op_zero_smul,add_zero,add_sub_cancel]

theorem restore (hs : G.Short k a b) (hu : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    normEvol (G.A 0 e) (G.principalRate J e) e t s =
      G.movingBasis J e t * G.movedFlow J e t s * (G.movingBasis J e s).inverse := by
  have hd (x) (hx : x ∈ Icc a b) : DifferentiableAt ℝ (G.movingBasis J e) x :=
    ((H.regular x hx).basis_smooth.comp x (f := fun y => (0,e,y)) (by fun_prop)).differentiableAt
      (by simp)
  have he := change_flow (S := G.movingBasis J e) (γ := fun _ => 0) H.pos
    (evolves_of_continuous H.moved_cont e) (evolves_of_continuous H.cont e)
    H.cont (hs.star_rate_cont J e) continuousOn_const hd (fun _ hx => H.equation hx) hu ht
  have hi : InversePair (G.movingBasis J e s) (G.movingBasis J e s).inverse :=
    inversePair_iff.mpr (H.regular _ hu).invertible
  simp only [sub_zero] at he
  rw [movedFlow,he,mul_assoc,hi.1,mul_one]

end OrderData

theorem OrderData.comparison {T : Op n}
    (H : G.OrderData J a b S.e C) (hs : G.Short k a b)
    (hu : Icc u v ⊆ Icc a b) (hD : 0 < D)
    (hb : G.MapControl k J ws S u v D (G.blockFlow J S.e) T) :
    Propagator.Comparison (G.movedMatrix J S.e) (G.blocks J S.e)
      (G.principalRate J S.e) (fun _ => 1) S.e u v (D*windowCost k S) (C*S.e^J) (b-a) := by
  have he := H.pos
  have hc := H.cost
  have hw := zero_lt_one.trans_le (hb.tiny.window_large k)
  refine ⟨H.moved_cont.mono hu,(hs.blocks_cont J _).mono hu,(hs.star_rate_cont J _).mono hu,
    continuousOn_const,fun _ _ => one_pos,by positivity,by positivity,
    (sub_pos.mpr (hs.center.1.trans hs.center.2)).le,?_,?_,?_⟩
  · intro s hs t ht
    rw [mul_one,mul_one]
    exact hb.pairs _ hs _ ht
  · intro t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr he)]
    exact (mul_le_mul_of_nonneg_left (H.error t (hu ht)) (one_div_pos.mpr he).le).trans_eq
      (by rw [pow_succ]; field_simp)
  intro s hs t ht
  rw [one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  exact sub_le_sub (hu ⟨hs.1.trans ht.1,ht.2⟩).2 (hu hs).1

end Graded
end ReturnLaws
