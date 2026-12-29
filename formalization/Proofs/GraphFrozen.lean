module

public import Statement
public import Proofs.GraphExpansion
public import Proofs.SurfaceHomology

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Order of tangency of the graph to the leading line -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

def order (D : Feedback s) := D.p + 10

def complementary (D : Feedback s) (x : ℝ) :=
  D.P.A 0 x - outer (D.r₀ x) (D.l₀ x)

def frozen (S : Shot s) (z : Plane) := (panel S 0 z.1,z.2)

def deviation (S : Shot s) (Y : Point s → Vec s) (z : Plane) :=
  Y (frozen S z) - z.2 • S.D.r₀ z.1

def forcing (S : Shot s) (Y : Point s → Vec s) (z : Plane) :=
  S.D.projection Y (frozen S z) • partial₂ Y (frozen S z) - S.D.ratio Y (frozen S z)

variable (h : S.D.Admissible S.fromU) (hy : S.D.Chart (order S.D) Y)
include h

theorem complementary_cont : ContinuousAt (complementary S.D) S.D.P.b := by
  have ha := (h.regular.matrix_at h.regular.center).comp S.D.P.b
    (f := fun x => ((0:ℝ),x)) (by fun_prop)
  exact (ha.sub (cd_outer h.row_smooth h.column_smooth)).continuousAt

omit h in
theorem frozen_center (S : Shot s) : frozen S (S.D.P.b,0) = (S.D.base,0) := by
  simp only [frozen,panel,dual,ite_true,base]

theorem frozen_smooth : ContDiffAt ℝ ∞ (frozen S) (S.D.P.b,0) := by
  unfold frozen panel dual
  simp only [ite_true]
  exact ((contDiffAt_fst.prodMk contDiffAt_const).prodMk
    (h.row_smooth.comp (S.D.P.b,(0:ℝ)) (f := Prod.fst) contDiffAt_fst)).prodMk contDiffAt_snd

include hy

theorem deviation_smooth :
    ContDiffAt ℝ (order S.D) (deviation S Y) (S.D.P.b,0) :=
  ((show ContDiffAt ℝ (order S.D) Y (frozen S (S.D.P.b,0)) by
    rw [frozen_center]; exact hy.smooth).comp _ ((frozen_smooth h).of_le (by simp))).sub
      (contDiffAt_snd.smul ((h.column_smooth.of_le (m := order S.D) (by simp)).comp (S.D.P.b,(0:ℝ)) (f := Prod.fst) contDiffAt_fst))

theorem forcing_smooth :
    ContDiffAt ℝ 1 (forcing S Y) (S.D.P.b,0) := by
  have hc : S.D.Chart (1+1) Y := hy.mono (by unfold order; omega)
  have ht := (frozen_smooth h).of_le (m := 1) (by simp)
  let q := frozen S (S.D.P.b,0)
  have hp : ContDiffAt ℝ 1 (S.D.projection Y) q := by
    unfold q; rw [frozen_center]; exact hc.project_smooth h
  have hv : ContDiffAt ℝ 1 (S.D.ratio Y) q := by
    unfold q; rw [frozen_center]; exact hc.ratio_smooth h
  have hd : ContDiffAt ℝ 1 (partial₂ Y) q := by
    unfold q; rw [frozen_center]; exact Surface.partial_smooth (j := 1) hc.smooth
  exact ((hp.comp _ (f := frozen S) ht).smul (hd.comp _ (f := frozen S) ht)).sub (hv.comp _ (f := frozen S) ht)

theorem deviation_deriv :
    ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), partial₂ (deviation S Y) z =
      partial₂ Y (frozen S z) - S.D.r₀ z.1 := by
  have ht := (frozen_smooth h).continuousAt.tendsto
  rw [frozen_center] at ht
  filter_upwards [(deviation_smooth h hy).eventually (by simp),
      ht.eventually (hy.smooth.eventually (by simp))] with ⟨x,m⟩ hv hw
  have hp : (order S.D:ℕ∞ω) ≠ 0 := by simp [order]
  have hd : HasDerivAt (fun t => t • S.D.r₀ x) (S.D.r₀ x) m := by
    simpa using (hasDerivAt_id' m).smul_const (S.D.r₀ x)
  exact (partial_eq (hv.differentiableAt hp)).unique
    ((partial_eq (hw.differentiableAt hp)).sub hd)


omit h hy in
theorem frozen_algebra {A : Op s} {l : Row s} {U T : Vec s} {rate₀ c : ℝ}
    (hr : A v = rate₀ • v) (hl : l v = 1) (hl' : l y = m)
    (he : (m*(rate₀ + m^p*c)) • T = A y + m^(p+1) • U) :
    (A-outer v l) (y-m • v) =
      rate₀ • (m • (T-v)) + m^(p+1) • (c • T - U) := by
  simp only [sub_apply,outer,ContinuousLinearMap.smulRight_apply,map_sub,map_smul,
    hr,hl,hl']
  rw [eq_sub_of_add_eq he.symm]
  module

theorem deviation_law :
    ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)),
      Surface.law (complementary S.D) S.D.P.lam (deviation S Y) (forcing S Y) (S.D.p+1) z := by
  have ht := (frozen_smooth h).continuousAt.tendsto
  rw [frozen_center] at ht
  have hc : S.D.Chart (1+1) Y := hy.mono (by unfold order; omega)
  have ha : ∀ᶠ x in 𝓝 S.D.P.b, x ∈ Icc S.D.P.u S.D.P.v :=
    eventually_mem_set.mpr (Icc_mem_nhds h.regular.span.1 h.regular.span.2)
  filter_upwards [slab_zero (cover_invariant h hc (by decide)),slab_zero (coeff_cover h hc),
    ht.eventually (hc.factored h),ht.eventually (hc.smooth.eventually (by simp)),
    continuousAt_fst.eventually ha,deviation_deriv h hy] with ⟨x,m⟩ hi he hn hd hx hv
  dsimp only at *
  have hl := (h.unitLine hx).1
  have hh := hi.2.2
  rw [zero_smul,zero_add,(cover_m (S := S) (e := 0) (x := x) (m := m)
    (hd.differentiableAt (by simp))).deriv,Graph.f,he,rate,ite_eq_left rfl,
    Feedback.field] at hh
  have hu : m^(S.D.p+1) • S.D.ratio Y (frozen S (x,m)) =
      S.D.N x ((cover S Y).Y 0 x m) 0 := hn le_rfl
  rw [← hu] at hh
  have hp : S.D.l₀ x ((cover S Y).Y 0 x m) = m := by
    simpa only [dual,ite_true] using hi.2.1
  rw [Surface.law,hv]
  exact frozen_algebra hl.1 hl.2.2 hp hh


theorem deviation_equation :
    Surface.Equation S.D.P.b (complementary S.D) S.D.P.lam (deviation S Y) (forcing S Y)
      (S.D.p+1) := by
  refine ⟨complementary_cont h,h.stable.invertible,h.lam_smooth.continuousAt,h.regular.stationary,
    ((forcing_smooth h hy).eventually (by simp)).mono fun _ hv => hv.continuousAt,
    (deviation_smooth h hy).of_le ?_,deviation_law h hy⟩
  exact_mod_cast (by unfold order; omega : S.D.p+1+1 ≤ order S.D)

theorem tangent : partial₂ Y (S.D.base,0) = S.D.r₀ S.D.P.b := by
  have hh := deviation_equation h hy
  have hp := h.order
  rw [show S.D.p+1 = S.D.p-1+1+1 by omega] at hh
  have he := hh.tangent
  rw [(deviation_deriv h hy).self_of_nhds,frozen_center] at he
  exact sub_eq_zero.mp he

theorem leading : (cover S Y).coeff S 0 S.D.P.b 0 = S.D.c := by
  rw [coeff_base h (hy.mono (k := 1+1) (by unfold order; omega)),factor_zero,tangent h hy]
  rfl

end Graph
end ReturnLaws

