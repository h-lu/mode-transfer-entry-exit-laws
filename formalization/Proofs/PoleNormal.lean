module

public import Statement
public import Proofs.PoleRegular
public import Proofs.PoleBoundary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Continuous primitive across both turns and its interior derivative -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

open Complex
variable {S : Set ℝ} {l q : ℝ → ℂ}

def normal (d : Fin k → ℝ) (l q : ℝ → ℂ) (t : ℝ) :=
  primitive (gap d (l t) t) (regular (gap d (l t) t) (q t))

theorem normal_cont (hc : ContinuousOn l S) (hq : ContinuousOn q S)
    (hi : ∀ t ∈ S, 0 ≤ (l t).im) (hg : ∀ t ∈ S, ∀ i, gap d (l t) t i ≠ 0)
    (hr : ∀ t ∈ S, q t = 0 → res (gap d (l t) t) = 0)
    (hp : ∀ t ∈ S, (∏ i, (gap d (l t) t i - 2*q t)) = ∏ i, gap d (l t) t i)
    (hs : ∀ t ∈ S, 0 < (regular (gap d (l t) t) (q t)).re) :
    ContinuousOn (normal d l q) S := by
  have hu (i) : ContinuousOn (fun t => gap d (l t) t i) S := by
    unfold gap; fun_prop
  have hv := regular_cont (g := fun t => gap d (l t) t) hu hq hg hr hp
  unfold normal primitive
  apply ContinuousOn.sub _ ((hv.clog (fun t ht => mem_slitPlane_iff.mpr
    (Or.inl (hs t ht)))).div_const 2)
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.mul
  exact (continuousOn_const.mul (hu i)).clog fun t ht =>
    slit_upper (by simpa only [gap,sub_im,ofReal_im,sub_zero] using hi t ht) (hg t ht i)

theorem normal_deriv (hl : HasDerivAt l w t) (hq : HasDerivAt q v t)
    (hi : 0 ≤ (l t).im) (hg : ∀ i, gap d (l t) t i ≠ 0)
    (hs : 0 < (regular (gap d (l t) t) (q t)).re) (hn : q t ≠ 0) :
    HasDerivAt (normal d l q) (rate (gap d (l t) t) (change d (l t) w t) + v/(2*q t)) t := by
  rw [regular_eq _ hn] at hs
  have hp := mem_slitPlane_iff.mpr (Or.inl hs)
  have hr := neg_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero hp)).1
  apply (primitive_deriv hl hq (fun i => slit_upper (by
    simpa only [gap,sub_im,ofReal_im,sub_zero] using hi) (hg i)) hr hn hp).congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.eventually (eventually_ne_nhds hn)] with s hs
  rw [normal,regular_eq _ hs]

end Pole
end ReturnLaws
