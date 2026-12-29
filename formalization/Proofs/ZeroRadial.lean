module

public import Statement
public import Proofs.HalfMap
public import Proofs.Planes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Polar level sets near a simple real zero -/

namespace Oscillator.Atlas
open Complex Metric
variable {c u w x : ℂ} {s t r δ σ A : ℝ} {Z : ℂ → Planes} {R : ℂ → ℝ}

def line (u : ℂ) := pair 0 (conjCLE u)

theorem line_norm (u : ℂ) : ‖line u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [planes_sq,line]

def ray (c u : ℂ) (s : ℝ) := c + s • u

theorem ray_dist (c : ℂ) (hu : ‖u‖ = 1) (hs : 0 ≤ s) : dist (ray c u s) c = s := by
  rw [ray,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg hs]

theorem ray_deriv (c u : ℂ) (s : ℝ) : HasDerivAt (ray c u) u s := by
  simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const u).const_add c)

theorem ray_mem (c : ℂ) (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) r) :
    ray c u s ∈ closedBall c r := by
  rw [mem_closedBall,ray_dist c hu hs.1]; exact hs.2

def level (Z : ℂ → Planes) (R : ℂ → ℝ) (c u : ℂ) (s : ℝ) :=
  ‖Z (ray c u s)‖^2 - R (ray c u s)^2

structure Radial (Z : ℂ → Planes) (R : ℂ → ℝ) (c : ℂ) (r σ : ℝ) : Prop where
  pos : 0 < R c
  size : 2*R c < r
  error : 0 ≤ σ
  small : σ ≤ 1/32
  residual : ‖Z c‖ ≤ σ*R c
  smooth : ∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ Z x ∧ ContDiffAt ℝ ∞ R x
  radius : ∀ x ∈ closedBall c r, 0 < R x ∧ ‖fderiv ℝ R x‖ ≤ σ
  uniform : ∀ x ∈ closedBall c r, ∀ u : ℂ, ‖u‖ = 1 → ‖fderiv ℝ Z x u - line u‖ ≤ 1/32
  precise : ∀ x ∈ closedBall c (2*R c), ∀ u : ℂ, ‖u‖ = 1 → ‖fderiv ℝ Z x u - line u‖ ≤ σ

namespace Radial
variable (h : Radial Z R c r σ)
include h

theorem rpos : 0 < r := by linarith only [h.pos,h.size]

theorem change (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) r) :
    |R (ray c u s)-R c| ≤ σ*s := by
  have hh := (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
    (f := R) (𝕜 := ℝ) (fun x hx => ((h.smooth x hx).2.differentiableAt (by simp)))
    (fun x hx => (h.radius x hx).2) (mem_closedBall_self h.rpos.le) (ray_mem c hu hs)
  rwa [Real.norm_eq_abs,← dist_eq_norm,ray_dist c hu hs.1] at hh

theorem along (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) r) :
    HasDerivAt (Z ∘ ray c u) (fderiv ℝ Z (ray c u s) u) s ∧
    HasDerivAt (R ∘ ray c u) (fderiv ℝ R (ray c u s) u) s := by
  obtain ⟨hz,hr⟩ := h.smooth _ (ray_mem c hu hs)
  exact ⟨(hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (ray_deriv c u s),
    (hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (ray_deriv c u s)⟩

theorem estimate (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) r)
    (hb : ∀ x ∈ closedBall c s, ‖fderiv ℝ Z x u - line u‖ ≤ A) :
    ‖Z (ray c u s) - s • line u‖ ≤ σ*R c+A*s := by
  let f := fun t => Z (ray c u t) - t • line u
  let g := fun t => fderiv ℝ Z (ray c u t) u - line u
  have hd (t) (ht : t ∈ Icc (0:ℝ) s) : HasDerivWithinAt f (g t) (Icc 0 s) t := by
    have hh := h.along hu (show t ∈ Icc (0:ℝ) r from ⟨ht.1,ht.2.trans hs.2⟩)
    have hl := (hasDerivAt_id' t).smul_const (line u)
    rw [one_smul] at hl
    exact (hh.1.fun_sub hl).hasDerivWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun t ht => hb _ (ray_mem c hu ⟨ht.1,ht.2.le⟩)) s (right_mem_Icc.mpr hs.1)
  rw [sub_zero,show f 0 = Z c by simp [f,ray]] at hh
  exact (norm_le_norm_add_norm_sub' (f s) (Z c)).trans (add_le_add h.residual hh)

theorem rough (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) r) :
    ‖Z (ray c u s) - s • line u‖ ≤ (R c+s)/32 ∧
    |R (ray c u s)-R c| ≤ s/32 := by
  constructor
  · apply (h.estimate hu hs (A := 1/32) (fun x hx =>
      h.uniform x (closedBall_subset_closedBall hs.2 hx) u hu)).trans
    linarith only [mul_le_mul_of_nonneg_right h.small h.pos.le]
  · exact (h.change hu hs).trans (by linarith only [mul_le_mul_of_nonneg_right h.small hs.1])

omit h in
theorem close (v : Planes) (hu : ‖u‖ = 1) (hs : 0 ≤ s) :
    |‖v‖-s| ≤ ‖v - s • line u‖ := by
  have hh := abs_norm_sub_norm_le v (s • line u)
  rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,line_norm,hu,mul_one] at hh

theorem inner (hu : ‖u‖ = 1) (hs : s ∈ Icc (0:ℝ) (R c/2)) :
    level Z R c u s < 0 := by
  obtain ⟨hh,ht⟩ := h.rough hu (show s ∈ Icc (0:ℝ) r from
    ⟨hs.1,by linarith only [hs.2,h.pos,h.size]⟩)
  have hh' := (abs_le.mp ((close _ hu hs.1).trans hh)).2
  have hl : ‖Z (ray c u s)‖ < R (ray c u s) := by
    linarith only [hh',h.pos,hs.2,(abs_le.mp ht).1]
  exact sub_neg.mpr (sq_lt_sq' (by linarith only [hl,norm_nonneg (Z (ray c u s))]) hl)

theorem outer (hu : ‖u‖ = 1) : 0 < level Z R c u (2*R c) := by
  have hs : 2*R c ∈ Icc (0:ℝ) r := ⟨by linarith only [h.pos],h.size.le⟩
  obtain ⟨hh,ht⟩ := h.rough hu hs
  have hh' := (abs_le.mp ((close _ hu hs.1).trans hh)).1
  have hl : R (ray c u (2*R c)) < ‖Z (ray c u (2*R c))‖ := by
    linarith only [hh',h.pos,(abs_le.mp ht).2]
  have hp := (h.radius _ (ray_mem c hu hs)).1
  exact sub_pos.mpr (sq_lt_sq' (by linarith only [hl,hp]) hl)

omit h in
theorem inner_estimate {z v y : Planes} (hs : 0 < s) (hv : ‖v‖ = 1)
    (hz : ‖z - s • v‖ ≤ s/8) (hy : ‖y-v‖ ≤ 1/32) :
    s/2 ≤ ⟪z,y⟫ := by
  have hu : ‖y‖ ≤ 2 := by linarith only [norm_le_norm_add_norm_sub' y v,hv,hy]
  have h₁ := (abs_real_inner_le_norm (z - s • v) y).trans
    (mul_le_mul hz hu (norm_nonneg _) (by positivity))
  have h₂ := (abs_real_inner_le_norm v (y-v)).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg v))
  rw [inner_sub_left,real_inner_smul_left,abs_le] at h₁
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hv,abs_le] at h₂
  linarith only [h₁.1,mul_le_mul_of_nonneg_left h₂.1 hs.le,hs]

theorem higher (hu : ‖u‖ = 1) (hs : s ∈ Icc (R c/2) r) :
    0 < deriv (level Z R c u) s := by
  have hp := (half_pos h.pos).trans_le hs.1
  have ht : s ∈ Icc (0:ℝ) r := ⟨hp.le,hs.2⟩
  have hx := ray_mem c hu ht
  obtain ⟨hz,hr⟩ := h.along hu ht
  have hd := (hz.norm_sq.fun_sub (hr.pow 2)).deriv
  simp only [Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one] at hd
  unfold level
  rw [hd]
  obtain ⟨hh,hb⟩ := h.rough hu ht
  have hi := inner_estimate hp ((line_norm u).trans hu)
    (hh.trans (show (R c+s)/32 ≤ s/8 by linarith only [hs.1,hp])) (h.uniform _ hx _ hu)
  obtain ⟨hrr,hrr'⟩ := h.radius _ hx
  have hu' := (fderiv ℝ R (ray c u s)).le_of_opNorm_le hrr' u
  rw [hu,mul_one,Real.norm_eq_abs,abs_le] at hu'
  have hrr'' : R (ray c u s) ≤ 3*s := by linarith only [(abs_le.mp hb).2,hp,hs.1]
  linarith only [hi,hp,mul_le_mul_of_nonneg_left (hu'.2.trans h.small) hrr.le,hrr'']


theorem cont (hu : ‖u‖ = 1) : ContinuousOn (level Z R c u) (Icc (R c/2) r) := by
  intro s hs
  obtain ⟨hz,hr⟩ := h.along hu (show s ∈ Icc (0:ℝ) r from
    ⟨(half_pos h.pos).le.trans hs.1,hs.2⟩)
  exact ((hz.continuousAt.norm.pow 2).sub (hr.continuousAt.pow 2)).continuousWithinAt

theorem increasing (hu : ‖u‖ = 1) : StrictMonoOn (level Z R c u) (Icc (R c/2) r) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.cont hu)
    (fun _ hs => h.higher hu (interior_subset hs))

theorem crossing (hu : ‖u‖ = 1) :
    ∃ s ∈ Ioo (R c/2) (2*R c), level Z R c u s = 0 := by
  have hl : R c/2 < 2*R c := by linarith only [h.pos]
  have hi := h.inner hu (right_mem_Icc.mpr (half_pos h.pos).le)
  have ho := h.outer hu
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hl.le
    ((h.cont hu).mono (Icc_subset_Icc_right h.size.le)) (show (0:ℝ) ∈ _ from ⟨hi.le,ho.le⟩)
  refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,he⟩
  · intro heq; rw [heq,he] at hi; exact hi.false
  · intro heq; rw [← heq,he] at ho; exact ho.false

theorem accurate (hu : ‖u‖ = 1) (hs : s ∈ Ioo (R c/2) (2*R c))
    (heq : level Z R c u s = 0) : |s/R c-1| ≤ 5*σ := by
  have ht : s ∈ Icc (0:ℝ) r := ⟨(half_pos h.pos).le.trans hs.1.le,hs.2.le.trans h.size.le⟩
  have hb := (close _ hu ht.1).trans (h.estimate hu ht (A := σ)
    (fun x hx => h.precise _ (closedBall_subset_closedBall hs.2.le hx) _ hu))
  have hh := (sq_eq_sq₀ (norm_nonneg _) (h.radius _ (ray_mem c hu ht)).1.le).mp
    (sub_eq_zero.mp heq)
  rw [hh,abs_le] at hb
  have hr := abs_le.mp (h.change hu ht)
  have hm := mul_le_mul_of_nonneg_left hs.2.le h.error
  rw [div_sub_one h.pos.ne',abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos,abs_le]
  constructor <;> linarith only [hb.1,hb.2,hr.1,hr.2,hm]

theorem signs (hu : ‖u‖ = 1) (ht : t ∈ Ioo (R c/2) (2*R c))
    (he : level Z R c u t = 0) (hs : s ∈ Icc (0:ℝ) r) :
    (level Z R c u s < 0 ↔ s < t) ∧ (level Z R c u s = 0 ↔ s = t) := by
  rcases le_total s (R c/2) with hl|hl
  · have hi := h.inner hu (show s ∈ Icc (0:ℝ) (R c/2) from ⟨hs.1,hl⟩)
    have hh := hl.trans_lt ht.1
    exact ⟨iff_of_true hi hh,iff_of_false hi.ne hh.ne⟩
  have ht' : t ∈ Icc (R c/2) r := ⟨ht.1.le,ht.2.le.trans h.size.le⟩
  have hs' : s ∈ Icc (R c/2) r := ⟨hl,hs.2⟩
  exact ⟨he ▸ (h.increasing hu).lt_iff_lt hs' ht',
    he ▸ (h.increasing hu).eq_iff_eq hs' ht'⟩

end Radial
end Oscillator.Atlas
end ReturnLaws
