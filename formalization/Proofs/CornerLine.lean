module

public import Statement
public import Proofs.CornerVelocity
public import Proofs.CornerBoundary
public import Proofs.ExteriorScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact transport along a smooth real section in the homogeneous chain -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

def linePrimitive (G : Graded n k 0) (m : ℕ) (P : ℝ → Line k) (t : ℝ) :=
  Real.log (coordinate G.lo (P t).r) - G.logFactor m t

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem factor_continuous (hl : Leader (F t) (absc (F t)) 0) :
    ContinuousAt (G.logFactor m) t := by
  have hd := ((hl.smooth.comp t (G.circle_cd m).contDiffAt).differentiableAt
    (by simp)).hasDerivAt.ofReal_comp
  exact (weight_deriv hd (Complex.ofReal_im _) (hc.gap_ne hl.root)
    (hc.leader_res hl)).continuousAt

theorem line_derivative (hp : Section F s t P) (hx : x ∈ Ioo s t) :
    HasDerivAt (G.linePrimitive m P) ((P x).l (deriv (fun u => (P u).r) x)) x := by
  have hu := Ioo_subset_Icc_self hx
  have hr := ((hp.smooth hu).1.differentiableAt (by simp)).hasDerivAt
  have hv := hc.log_velocity (hp.2 x hu).1 (hp.unit hu) (by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact ⟨(P y).l,hp.unit hy⟩) hr
  have hd := ((coordinate G.lo).hasFDerivAt.comp_hasDerivAt x hr).log (hc.head_ne (hp.unit hu))
  apply (hd.fun_sub hv).congr_deriv
  exact sub_sub_cancel _ _

theorem line_integral (hp : Section F s t P) (hst : s ≤ t) :
    (∫ x in s..t, (P x).l (deriv (fun u => (P u).r) x)) =
      G.linePrimitive m P t - G.linePrimitive m P s := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst _ (fun _ hx =>
    hc.line_derivative hp hx)
  · apply ContinuousOn.intervalIntegrable_of_Icc hst
    intro x hx
    obtain ⟨hr,hl⟩ := hp.smooth hx
    exact (hl.continuousAt.clm_apply
      (hr.derivWithin (m := 1) (by simp)).continuousAt).continuousWithinAt
  · intro x hx
    have hd := (coordinate G.lo).continuous.continuousAt.comp (hp.smooth hx).1.continuousAt
    exact ((hd.log (hc.head_ne (hp.unit hx))).sub
      (hc.factor_continuous (hp.2 x hx).1)).continuousWithinAt

theorem line_transport (hp : Section F s t P) (hst : s ≤ t) :
    transport P t s = Real.exp (G.linePrimitive m P s - G.linePrimitive m P t) •
      outer (P t).r (P s).l := by
  rw [transport,hc.line_integral hp hst,neg_sub]

end Chain

end Graded
end ReturnLaws
