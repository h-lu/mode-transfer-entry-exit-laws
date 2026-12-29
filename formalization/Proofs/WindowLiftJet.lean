module

public import Statement
public import Proofs.WindowStateJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Lifting the scalar state into the original space and differentiating the lift -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

abbrev Lift (n : ℕ) := Vec 2 →L[ℝ] Vec n
def liftState (W : Window n) (f : ℝ → Op n) (t : ℝ) : Lift n :=
  ((W.basis f t).comp (insertAt n 2 0)).comp (W.state f 0 t).inverse
def liftJet (W : Window n) (f : ℝ → Op n) (t : ℝ) : Lift n :=
  ((W.moveJet f t).comp (insertAt n 2 0) - (W.liftState f t).comp (W.stateJet f t)).comp
    (W.state f 0 t).inverse

theorem lift_apply (hi : InversePair (W.state f 0 t) (W.state f 0 t).inverse) (v : Vec 2) :
    W.liftState f t (W.state f 0 t v) = W.basis f t (insertAt n 2 0 v) := by
  simp only [liftState,ContinuousLinearMap.comp_apply]
  rw [← mul_apply_eq_comp,hi.2,one_apply_eq_self]

namespace Family
variable (h : W.Family (fun _ => f))
include h

theorem fixed_basis (ht : t ∈ Icc W.a W.b) : ContDiffAt ℝ ∞ (W.basis f) t :=
  (h.frame ht).self_of_nhds.2.comp t (f := fun x => ((0:ℝ),x)) (by fun_prop)

theorem state_inv_zero (ht : t ∈ Icc W.a W.b) :
    InversePair (W.state f 0 t) (W.state f 0 t).inverse :=
  (h.fixed_sites ht).self_of_nhds.inv

theorem lift_smooth (ht : t ∈ Icc W.a W.b) : ContDiffAt ℝ ∞ (W.liftState f) t := by
  have hd := (h.fixed_sites ht).self_of_nhds.state
  have hi := inversePair_iff.mp (h.state_inv_zero ht)
  have hv := (hi.contDiffAt_map_inverse (n := ∞)).comp t hd
  exact ((h.fixed_basis ht).clm_comp contDiffAt_const).clm_comp hv

theorem lift_all (ht : t ∈ Icc W.a W.b) (v : Vec 2) : ∃ u, W.state f 0 t u = v := by
  refine ⟨(W.state f 0 t).inverse v,?_⟩
  rw [← mul_apply_eq_comp,(h.state_inv_zero ht).1,one_apply_eq_self]

theorem lift_row (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    W.p t (W.liftState f t v) = coordinate 0 v := by
  obtain ⟨u,rfl⟩ := h.lift_all ht v
  rw [lift_apply (h.state_inv_zero ht),state_fst]
  exact first (h.limit ht).rows u

theorem lift_jet (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    W.moveJet f t (insertAt n 2 0 v) = W.liftJet f t (W.state f 0 t v) +
      W.liftState f t (W.stateJet f t v) := by
  simp only [liftJet,ContinuousLinearMap.comp_apply,sub_apply]
  rw [← mul_apply_eq_comp,(h.state_inv_zero ht).2,one_apply_eq_self,sub_add_cancel]

theorem lift_space (ht : t ∈ Icc W.a W.b) (v : Vec 2) :
    deriv (W.basis f) t (insertAt n 2 0 v) = deriv (W.liftState f) t (W.state f 0 t v) +
      W.liftState f t (deriv (W.state f 0) t v) := by
  have hi := inversePair_iff.mp (h.state_inv_zero ht)
  have hs := ((h.fixed_sites ht).self_of_nhds.state.differentiableAt (by simp)).hasDerivAt
  have hv := ((h.lift_smooth ht).differentiableAt (by simp)).hasDerivAt.clm_apply
    (hs.clm_apply (hasDerivAt_const t v))
  have hu := ((h.fixed_basis ht).differentiableAt (by simp)).hasDerivAt.clm_apply
    (hasDerivAt_const t (insertAt n 2 0 v))
  simp only [map_zero,add_zero] at hv hu
  apply hu.unique (hv.congr_of_eventuallyEq _)
  filter_upwards [hs.continuousAt.eventually hi.eventually_nhds] with x hx
  exact (lift_apply (inversePair_iff.mpr hx) v).symm

end Family

end Window
end ReturnLaws
