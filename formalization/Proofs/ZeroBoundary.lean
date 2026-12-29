module

public import Statement
public import Proofs.ZeroTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The simple zero and physical polar boundary at a large index -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

structure Family (D : Oscillator) (w : ℂ) (j : ℤ) (δ η : ℝ) : Prop where
  nonzero : D.aStar ≠ 0
  all : Global D w δ
  tiny : η ≤ 1/2048
  jet : Jet (response D j) w η
  rad : ∀ x ∈ closedBall w 1, ContDiffAt ℝ ∞ (D.radius j) x ∧
    0 < D.radius j x ∧ D.radius j x ≤ η ∧ ‖fderiv ℝ (D.radius j) x‖ ≤ η
  data : ∀ x ∈ closedBall w 1, ContDiffAt ℝ ∞ (parameters j) x ∧
    Coord j x (parameters j x).1 (parameters j x).2 ∧ (parameters j x).1 < δ ∧
    (parameters j x).1 ≤ η

theorem families (hD : D.Analytic) (hw : D.Center w) (hg : Global D w δ) :
    ∃ K > 0, ∀ᶠ j in atTop, Family D w j δ (K*rate j) := by
  obtain ⟨A,ha,h⟩ := jets hD hw
  let K := A+2
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [h,radius_bounds (a_ne hD) w,disk w,rate_bound,
    (rate_small.const_mul K).eventually_lt_const (by norm_num : K*0 < 1/2048),
    uniform_small w (show Small (fun e => e < δ) from ScaleLimit.id_zero.eventually_lt_const hg.pos)]
    with j hj hr hd hb ht he
  have hp := (one_div_pos.mpr hb.1).trans_le hb.2
  have hl : rate j ≤ K*rate j := le_mul_of_one_le_left hp.le (by unfold K; linarith)
  refine ⟨a_ne hD,hg,ht.le,hj.mono (mul_le_mul_of_nonneg_right
    (show A ≤ K by unfold K; linarith) hp.le),?_,?_⟩
  · intro x hx
    obtain ⟨hs,hr',h₁,h₂⟩ := hr x hx
    exact ⟨hs,hr',h₁.trans hl,h₂.trans hl⟩
  intro x hx
  obtain ⟨hs,hq,h₁⟩ := hd x hx
  refine ⟨hs,hq,he x hx,h₁.trans ?_⟩
  rw [← mul_one_div]
  exact mul_le_mul (show 2 ≤ K by unfold K; linarith) hb.2 (one_div_pos.mpr hb.1).le
    (by unfold K; positivity)

namespace Family
variable (h : Family D w j δ η)
include h

theorem chart (hx : x ∈ ball w 1) : Chart w j x δ := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  obtain ⟨_,hq,hl,_⟩ := h.data _ (ball_subset_closedBall hy)
  exact ⟨in_strip ((mem_ball.mp hy).trans (by linarith [Real.pi_gt_three])),
    hq,hl,fun _ _ hh => hh.params⟩

theorem reach (hr : Root (response D j) w c η) :
    closedBall c width ⊆ ball w 1 :=
  (hr.subset (by linarith only [h.tiny])).trans (closedBall_subset_ball (by norm_num))

theorem near (hr : Root (response D j) w c η) : c ∈ ball w 1 :=
  h.reach hr (mem_closedBall_self width_pos.le)

theorem simple (hr : Root (response D j) w c η) : D.Simple w j c δ := by
  have hc := ball_subset_closedBall (h.near hr)
  obtain ⟨hs,hq,_⟩ := h.data _ hc
  obtain ⟨he,hd,hi⟩ := physical_simple h.nonzero hq.1 hs (h.jet.smooth _ hc) hr
  refine ⟨h.chart (h.near hr),he,hd,hi,?_⟩
  intro x hx e ν hq' he'
  rw [← response_zero h.nonzero hq']
  constructor
  · intro hz
    have hh := h.all.localize e ν j x hx hq' he'
      (Or.inl ((response_zero h.nonzero hq').mp hz))
    apply hr.unique _ _ hz
    rw [mem_closedBall]; unfold width at hh; linarith
  · rintro rfl; exact hr.zero

theorem radial (hr : Root (response D j) w c η) :
    Radial (response D j) (D.radius j) c width (10*η) := by
  obtain ⟨_,hq,he,hb⟩ := h.data _ (ball_subset_closedBall (h.near hr))
  apply hr.radial h.jet (by linarith only [h.tiny]) h.rad
  have ht := h.all.test _ ⟨hq.1,he⟩ _ hq.2.1
  rw [physical_norm h.nonzero hq,mul_comm η]
  exact mul_le_mul_of_nonneg_left ((ht.zero ((response_zero h.nonzero hq).mp hr.zero)).trans hb)
    (h.rad _ (ball_subset_closedBall (h.near hr))).2.1.le

theorem sign (hr : Root (response D j) w c η) (hu : ‖u‖ = 1) (hs : 0 ≤ s)
    (hx : Strip w (ray c u s)) (hq : Coord j (ray c u s) e ν) (he : e < δ) :
    (‖D.Y e ν 4‖ < 1 ↔ s < polar (response D j) (D.radius j) c u) ∧
    (‖D.Y e ν 4‖ = 1 ↔ s = polar (response D j) (D.radius j) c u) := by
  have hd := h.radial hr
  by_cases hh : s ≤ width
  · have h₁ := hd.decide hu (show s ∈ Icc (0:ℝ) width from ⟨hs,hh⟩)
    have hp := (hd.radius _ (ray_mem c hu ⟨hs,hh⟩)).1
    rw [physical_norm h.nonzero hq,mul_lt_iff_lt_one_right hp,
      mul_eq_left₀ hp.ne'] at h₁
    exact h₁
  have hf : 1 < ‖D.Y e ν 4‖ := by
    by_contra! hb
    have hl := h.all.localize e ν j _ hx hq he (Or.inr hb)
    have ht := dist_triangle (ray c u s) w c
    rw [ray_dist c hu hs,dist_comm w c] at ht
    unfold width at hl hh
    linarith only [ht,hl,hr.near,h.tiny,hh]
  have hp := (hd.precision hu).2.2.trans_lt (lt_of_not_ge hh)
  exact ⟨iff_of_false hf.not_gt hp.not_gt,iff_of_false hf.ne' hp.ne'⟩

theorem boundary (hr : Root (response D j) w c η) (hb : 50*η ≤ A) :
    D.Boundary w j c δ A (polar (response D j) (D.radius j) c) := by
  have hd := h.radial hr
  refine ⟨hd.pos,hd.smooth_near,?_⟩
  intro u hu
  obtain ⟨hp,hh,hl⟩ := hd.precision hu
  refine ⟨hp,hh.trans (by linarith only [hb]),?_,?_⟩
  · intro s hs
    exact h.chart (h.reach hr (ray_mem c hu ⟨hs.1,hs.2.trans hl⟩))
  intro s hs
  dsimp only
  intro hx e ν hq he
  obtain ⟨h₁,h₂⟩ := h.sign hr hu hs hx hq he
  have ht := h.all.test _ ⟨hq.1,he⟩ _ hq.2.1
  exact ⟨ht.inside.trans h₁,h₂,fun hh' => ht.unit 4 (by constructor <;> norm_num)
    (h₂.mpr hh')⟩

theorem solve (hb : 50*η ≤ A) : ∃ c ρ, dist c w ≤ A ∧ D.Simple w j c δ ∧
    D.Boundary w j c δ A ρ := by
  obtain ⟨c,hr⟩ := h.jet.root (by linarith only [h.tiny])
  exact ⟨c,_,by linarith only [hr.near,hb,dist_nonneg (x := c) (y := w)],
    h.simple hr,h.boundary hr hb⟩

end Family
end Atlas
end Oscillator
end ReturnLaws
