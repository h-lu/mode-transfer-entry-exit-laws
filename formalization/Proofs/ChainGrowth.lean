module

public import Statement
public import Proofs.ChainTails

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Logarithmic tail cost and convergence of the integrated action -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction Metric Spectral
variable {n g k m J j l : ℕ} {G : Graded n g 0}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol w D M : ℝ}
    {S : Scale 0} {i p : Fin g} {F : ℝ → Op g}

theorem Powers.sections (hp : G.Powers k m J a b) (hh : 0 < h) (R : ℝ) :
    Small fun r => ∀ u v, G.Ends a b h u v →
      (powered k m r).t G.c u < -R ∧ R < (powered k m r).t G.c v := by
  have ht : Tendsto (fun r : ℝ => R*r^m) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow m
    simpa only [id,zero_pow (by have := hp.start; omega : m ≠ 0),mul_zero] using h.const_mul R
  filter_upwards [ScaleLimit.pos,ht.eventually (gt_mem_nhds hh)] with r hr hv u v hu
  have ha : 0 < r^m := pow_pos hr _
  simp only [Scale.t,powered,div_lt_iff₀ ha,lt_div_iff₀ ha]
  constructor <;> linarith only [hv,hu.1.2,hu.2.1]

theorem power_log_cost (m : ℕ) (hD : 0 < D) (hC : 0 ≤ C) (htol : 0 < tol) :
    Small fun r => ∀ x y, 0 < x → 0 < y → r^m*x ≤ D → r^m*y ≤ D →
      C*r*(Real.log x + Real.log y) < tol := by
  have ht : Tendsto (fun r : ℝ => Real.log r * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hu : Tendsto (fun r : ℝ => r * Real.log D) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (Real.log D)
  have H := (hu.sub (ht.const_mul (m:ℝ))).const_mul (2*C)
  simp only [mul_zero,sub_zero] at H
  filter_upwards [ScaleLimit.pos,H.eventually (gt_mem_nhds htol)] with r hr hh x y hx hy hx' hy'
  have log_le (w : ℝ) (hw : 0 < w) (hu : r^m*w ≤ D) :
      Real.log w ≤ Real.log D - m*Real.log r := by
    rw [← Real.log_pow,← Real.log_div hD.ne' (pow_pos hr m).ne']
    exact Real.log_le_log hw ((le_div_iff₀' (pow_pos hr m)).mpr hu)
  exact (mul_le_mul_of_nonneg_left (add_le_add (log_le x hx hx') (log_le y hy hy'))
    (mul_nonneg hC hr.le)).trans_lt (by convert hh using 1; ring)

theorem Powers.estimate (hp : G.Powers k m J a b) (hh : 0 < h) (ht : 0 < tol) :
    Small fun r => ∀ u v, G.Ends a b h u v →
      let S := powered k m r
      IntegralEstimate (G.gainRate k m J r) (S.t G.c u) (S.t G.c v)
        (∫ t, G.gainRate k m J 0 t) ((∫ t, |G.gainRate k m J 0 t|)+tol) tol := by
  have ht' : 0 < tol/3 := by positivity
  obtain ⟨C,hC,hall⟩ := hp.tail_both
  obtain ⟨R,⟨hu,hl,he⟩,hR⟩ := (hall.and (eventually_gt_atTop (4*C/(tol/3)))).exists
  have hR' := zero_lt_one.trans_le hu
  have hlarge : 4*(C/R) < tol/3 := by
    rw [← mul_div_assoc,div_lt_iff₀ hR']
    exact (div_lt_iff₀' ht').mp hR
  let ε := (tol/3)/(2*R)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε*(2*R) = tol/3 := div_mul_cancel₀ _ (by positivity)
  have hd := sub_pos.mpr (hp.short.center.1.trans hp.short.center.2)
  filter_upwards [ScaleLimit.pos,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hp.sections hh R,power_log_cost m hd hC.le ht',mem_nhdsWithin_of_mem_nhds (hp.core R hε)]
    with r hr hr' hs hlog hcore u v huv
  let S := powered k m r
  have ha : 0 < S.α := pow_pos hr _
  obtain ⟨h₁,h₂⟩ := hs u v huv
  have h₃ : r^m * -S.t G.c u ≤ b-a := by
    change S.α * -S.t G.c u ≤ b-a
    rw [Scale.t,mul_neg,mul_div_cancel₀ _ ha.ne']
    linarith only [huv.1.1,hp.short.center.2]
  have h₄ : r^m * S.t G.c v ≤ b-a := by
    change S.α * S.t G.c v ≤ b-a
    rw [Scale.t,mul_div_cancel₀ _ ha.ne']
    linarith only [huv.2.2,hp.short.center.1]
  have hc := hlog _ _ (neg_pos.mpr (h₁.trans (neg_neg_of_pos hR'))) (hR'.trans h₂) h₃ h₄
  have hi := (hp.current_cont hr).mono (huv.scaled ha)
  refine Action.compare hu h₁.le h₂.le hC.le (mul_nonneg hC.le hr.le) hi hp.origin_cont
    (fun t hmem h => he r ⟨hr,hr'.le⟩ _ h (huv.sub (x_mem ha hmem))) hl hcore ?_
  linarith only [hε',hlarge,hc]

theorem Powers.growth (hp : G.Powers k m J a b) (hh : 0 < h) :
    ∃ C > 0, ∀ tol > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      Growth (G.rate J S) (G.lam 0) u v S.α (∫ t, G.gainRate k m J 0 t) C tol := by
  have hi : 0 ≤ ∫ t, |G.gainRate k m J 0 t| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(∫ t, |G.gainRate k m J 0 t|)+1,by positivity,fun tol ht => ?_⟩
  apply powered_small (P := fun S => ∀ u v, G.Ends a b h u v →
    Growth (G.rate J S) (G.lam 0) u v S.α (∫ t, G.gainRate k m J 0 t)
      ((∫ t, |G.gainRate k m J 0 t|)+1) tol) hp.short.order
  filter_upwards [ScaleLimit.pos,hp.estimate hh (lt_min ht zero_lt_one)] with r hr he u v huv
  let S := powered k m r
  have ha : 0 < S.α := pow_pos hr _
  have hv := (huv.lt hh).le
  have hc : ContinuousOn (G.rate J S) (Icc u v) := by
    intro x hx
    have hd := (hp.short.reduced_near (huv.sub hx) J S.e).self_of_nhds
    exact ((absc_continuous G.dim_pos).continuousAt.comp
      (hd.continuousAt.comp (x := x) (f := fun y => ((0:Vec 0),S.e,y)) (by fun_prop))).continuousWithinAt
  exact physical_estimate ha G hv (hc.intervalIntegrable_of_Icc hv)
    (fun x hx => hp.diff hr (huv.sub hx))
    ((he _ _ huv).mono (add_le_add_right (min_le_right _ _) _) (min_le_left _ _))

theorem Short.window_growth (hs : G.Short k a b) (hk : 3 ≤ k) (hh : 0 < h) :
    Integrable (G.windowDensity k) ∧
    ∃ C > 0, ∀ tol > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k 1 e
      Growth (G.rate (gradeOrder k) S) (G.lam 0) u v S.α (∫ t, G.windowDensity k t) C tol := by
  have hp := hs.powers hk (gradeOrder k)
  have eq : G.gainRate k 1 (gradeOrder k) 0 = G.windowDensity k := by
    ext t
    rw [hp.origin,hs.window_pencil hk,windowDensity]
  rw [← eq]
  exact ⟨hp.integrable,hp.growth hh⟩

end Graded
end ReturnLaws
