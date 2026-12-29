module

public import Statement
public import Proofs.TurningRoot
public import Proofs.SmoothDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth divided differences at a moving root, also on the diagonal -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

def average (Q : E → ℝ → ℝ) (L : E → ℝ) (p : E) (t : ℝ) :=
  ∫ u in (0:ℝ)..1, deriv (Q p) (L p + u*(t - L p))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem divide_eq (h : ∀ u ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ 1 (Q p) (L p + u*(t-L p))) :
    divide Q L p t = average Q L p t := by
  by_cases ht : t = L p
  · subst t
    simp [average,at_root]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [restore,average,← intervalIntegral.integral_const_mul]
  have hd (u) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => Q p (L p + u*(t-L p)))
        ((t-L p)*deriv (Q p) (L p + u*(t-L p))) u := by
    have hv : HasDerivAt (fun u => L p + u*(t-L p)) (t-L p) u := by
      simpa using (((hasDerivAt_id' u).mul_const (t-L p)).const_add (L p))
    simpa only [mul_comm (t-L p)] using!
      ((h u hu).differentiableAt one_ne_zero).hasDerivAt.comp u hv
  have hc : ContinuousOn (fun u => (t-L p)*deriv (Q p) (L p + u*(t-L p))) (uIcc 0 1) := by
    intro u hu
    exact (continuousAt_const.mul (((h u hu).derivWithin (m := 0) (by simp)).continuousAt.comp
      (f := fun u => L p + u*(t-L p)) (by fun_prop))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

theorem average_cd (hl : ContDiffAt ℝ ∞ L p)
    (h : ContDiffAt ℝ ∞ (Function.uncurry Q) (p,L p)) :
    ContDiffAt ℝ ∞ (Function.uncurry (average Q L)) (p,L p) := by
  apply smooth_average (a := 0) (b := 1)
    (F := fun (z : E × ℝ) u => deriv (Q z.1) (L z.1 + u*(z.2 - L z.1)))
  intro u hu
  let m := fun z : (E × ℝ) × ℝ => L z.1.1 + z.2*(z.1.2-L z.1.1)
  have hm : ContDiffAt ℝ ∞ m ((p,L p),u) := by
    have hd := hl.comp ((p,L p),u) (f := fun z : (E × ℝ) × ℝ => z.1.1) contDiffAt_fst.fst
    exact hd.add (contDiffAt_snd.mul (contDiffAt_fst.snd.sub hd))
  apply partial_smooth (f := fun z : (E × ℝ) × ℝ => Q z.1.1) (g := m) _ hm
  have he : L p = m ((p,L p),u) := by simp [m]
  rw [← he]
  exact h.comp (((p,L p),u),L p) (f := fun z : ((E × ℝ) × ℝ) × ℝ => (z.1.1.1,z.2))
    (by fun_prop)

theorem divide_cd (hl : ContDiffAt ℝ ∞ L p)
    (h : ContDiffAt ℝ ∞ (Function.uncurry Q) (p,L p))
    (ht : ContDiffAt ℝ ∞ (Function.uncurry Q) (p,t)) :
    ContDiffAt ℝ ∞ (Function.uncurry (divide Q L)) (p,t) := by
  by_cases ht' : t = L p
  · subst t
    apply (average_cd hl h).congr_of_eventuallyEq
    have hc : ∀ᶠ z : E × ℝ in 𝓝 (p,L p), ∀ u ∈ uIcc (0:ℝ) 1,
        ContDiffAt ℝ 1 (Function.uncurry Q) (z.1,L z.1 + u*(z.2-L z.1)) := by
      apply isCompact_uIcc.eventually_forall_of_forall_eventually
      intro u hu
      have hd : ContinuousAt (fun z : (E × ℝ) × ℝ =>
          (z.1.1,L z.1.1 + z.2*(z.1.2-L z.1.1))) ((p,L p),u) := by
        have hb : ContinuousAt (fun z : (E × ℝ) × ℝ => L z.1.1) ((p,L p),u) :=
          hl.continuousAt.comp continuousAt_fst.fst
        exact continuousAt_fst.fst.prodMk
          (hb.add (continuousAt_snd.mul (continuousAt_fst.snd.sub hb)))
      apply hd.eventually
      simpa using ((h.of_le (m := 1) (by simp)).eventually (by simp))
    filter_upwards [hc] with z hz
    apply divide_eq
    exact fun u hu => (hz u hu).comp _ (f := fun t => (z.1,t)) (by fun_prop)
  have hb : ContDiffAt ℝ ∞ (fun z : E × ℝ => L z.1) (p,t) := hl.comp _ contDiffAt_fst
  have hv := h.comp (p,t) (f := fun z : E × ℝ => (z.1,L z.1)) (contDiffAt_fst.prodMk hb)
  apply ((ht.sub hv).div (contDiffAt_snd.sub hb) (sub_ne_zero.mpr ht')).congr_of_eventuallyEq
  filter_upwards [(continuousAt_snd.sub hb.continuousAt).eventually_ne (sub_ne_zero.mpr ht')] with z hz
  exact quotient (sub_ne_zero.mp hz)

end Turning
end ReturnLaws
