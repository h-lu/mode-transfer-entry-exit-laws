module

public import Statement
public import Proofs.ZeroRadial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth radial solution in all directions -/

namespace Oscillator.Atlas
open Complex Metric
variable {c u w x : ℂ} {s t r δ σ A : ℝ} {Z : ℂ → Planes} {R : ℂ → ℝ}
open NormedSpace

theorem scalar_inverse {g : ℝ → ℝ} (hg : 0 < deriv g s) :
    (fderiv ℝ g s).IsInvertible := by
  let F := fderiv ℝ g s
  have hh : F 1 ≠ 0 := hg.ne'
  have hi : F.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change F x = 0 at hx
    have hp := F.map_smul x 1
    rw [smul_eq_mul,mul_one,hx,smul_eq_mul] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_right hh
  exact ⟨ContinuousLinearEquiv.ofBijective F hi
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hi))),rfl⟩

def polar (Z : ℂ → Planes) (R : ℂ → ℝ) (c u : ℂ) :=
  Classical.epsilon fun s => s ∈ Ioo (R c/2) (2*R c) ∧ level Z R c (NormedSpace.normalize u) s = 0

namespace Radial
variable (h : Radial Z R c r σ)
include h

theorem choose (hu : u ≠ 0) :
    polar Z R c u ∈ Ioo (R c/2) (2*R c) ∧ level Z R c (NormedSpace.normalize u) (polar Z R c u) = 0 :=
  Classical.epsilon_spec (h.crossing (norm_normalize hu))

theorem near (hs : s ∈ Ioo (R c/2) (2*R c)) : s ∈ Icc (0:ℝ) r :=
  ⟨(half_pos h.pos).le.trans hs.1.le,hs.2.le.trans h.size.le⟩

theorem smooth_polar (hu : u ≠ 0) : ContDiffAt ℝ ∞ (polar Z R c) u := by
  let G := fun v : ℂ => level Z R c (NormedSpace.normalize v)
  let t := polar Z R c u
  have ht := h.choose hu
  have hn := norm_normalize hu
  have hh : ContDiffAt ℝ ∞ (Function.uncurry G) (u,t) := by
    obtain ⟨hz,hr⟩ := h.smooth _ (ray_mem c hn (h.near ht.1))
    have hp : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ray c (NormedSpace.normalize p.1) p.2) (u,t) := by
      have ha : ContDiffAt ℝ ∞ (@Prod.fst ℂ ℝ) (u,t) := contDiffAt_fst
      have hm := ha.norm ℝ hu
      exact contDiffAt_const.add (contDiffAt_snd.smul ((hm.inv (norm_ne_zero_iff.mpr hu)).smul ha))
    exact ((hz.comp (u,t) hp).norm_sq ℝ).sub ((hr.comp (u,t) hp).pow 2)
  have hi := h.higher hn (show t ∈ Icc (R c/2) r from
    ⟨ht.1.1.le,(h.near ht.1).2⟩)
  refine implicit_smooth (G := G) hh (scalar_inverse hi) ht.2
    (isOpen_Ioo.mem_nhds ht.1) ?_
  filter_upwards [isOpen_ne.mem_nhds hu] with v hv
  intro s hs he
  have hd := h.choose hv
  exact (((h.signs (norm_normalize hv) hd.1 hd.2 (h.near hs)).2).mp he).symm

theorem smooth_near : SmoothNear (polar Z R c) {u | ‖u‖ = 1} := by
  refine ⟨{u | u ≠ 0},isOpen_ne,fun u hu => ?_,fun _ hu => (h.smooth_polar hu).contDiffWithinAt⟩
  exact norm_ne_zero_iff.mp ((show ‖u‖ = 1 from hu).trans_ne one_ne_zero)

theorem root (hu : ‖u‖ = 1) :
    polar Z R c u ∈ Ioo (R c/2) (2*R c) ∧ level Z R c u (polar Z R c u) = 0 := by
  simpa only [normalize_eq_self_of_norm_eq_one hu] using
    h.choose (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))

theorem precision (hu : ‖u‖ = 1) :
    0 < polar Z R c u ∧ |polar Z R c u/R c-1| ≤ 5*σ ∧ polar Z R c u ≤ r := by
  obtain ⟨ht,he⟩ := h.root hu
  exact ⟨(half_pos h.pos).trans ht.1,h.accurate hu ht he,(h.near ht).2⟩

theorem decide (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) r) :
    (‖Z (ray c u s)‖ < R (ray c u s) ↔ s < polar Z R c u) ∧
    (‖Z (ray c u s)‖ = R (ray c u s) ↔ s = polar Z R c u) := by
  obtain ⟨ht,he⟩ := h.root hu
  have hd := h.signs hu ht he hs
  have hp := (h.radius _ (ray_mem c hu hs)).1
  simpa only [level,sub_neg,sub_eq_zero,sq_lt_sq₀ (norm_nonneg _) hp.le,
    sq_eq_sq₀ (norm_nonneg _) hp.le] using hd

end Radial
end Oscillator.Atlas
end ReturnLaws
