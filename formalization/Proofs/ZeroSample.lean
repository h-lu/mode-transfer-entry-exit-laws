module

public import Statement
public import Proofs.ZeroOutput

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform error for bounded complex perturbations -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z : ℂ}
namespace Atlas
variable {u v : Parameter} {d b c : ℂ}
variable {B₀ C₀ : Track}

abbrev Domain := (ℝ × ℝ) × Parameter × ℂ

def mainTerm (D : Oscillator) (q : Domain) := sample D q.1.1 q.1.2 q.2.1 q.2.2

def coeff (q : Domain) :=
  (shape q.1.1 q.2.1 q.2.2, sqrtP (1+q.1.1*q.2.2), offset q.1.1 q.2.1 q.2.2)

theorem sample_smooth (hD : D.HolomorphicOnZone) (v : Parameter × ℂ) :
    ContDiffAt ℝ ∞ (mainTerm D) ((0,2),v) ∧
    ContDiffAt ℝ ∞ coeff ((0,2),v) := by
  let q : Domain := ((0,2),v)
  have hw : 0 < (1+(q.1.1:ℂ)*q.2.2).re := by simp [q]
  have hn := ne_zero_of_re_pos hw
  have he : ContDiffAt ℝ ∞ (fun y : Domain => (y.1.1:ℂ)) q :=
    ofRealCLM.contDiff.contDiffAt.comp q (f := fun y : Domain => y.1.1) (by fun_prop)
  have hv' : ContDiffAt ℝ ∞ (fun y : Domain => (y.1.2:ℂ)) q :=
    ofRealCLM.contDiff.contDiffAt.comp q (f := fun y : Domain => y.1.2) (by fun_prop)
  have hw' : ContDiffAt ℝ ∞ (fun y : Domain => 1+(y.1.1:ℂ)*y.2.2) q := by fun_prop
  have ht := ((sqrtP_smooth hw).restrict_scalars ℝ).comp q hw'
  have hl := ((Complex.contDiffAt_log (n := ∞) (Or.inl hw)).restrict_scalars ℝ).comp q hw'
  have hz := z₀_ne q.1.2
  obtain ⟨U,ho,hu,_,hc⟩ := hD
  have hv : I*q.1.2 ∈ U := hu (zone_saddle (show q.1.2 ∈ band by
    unfold q; constructor <;> norm_num))
  have hC : ContDiffAt ℝ ∞ (fun y : Domain => D.C (I*y.1.2)) q :=
    (((hc.contDiffOn (n := ∞) ho).contDiffAt (ho.mem_nhds hv)).restrict_scalars ℝ).comp q
      (f := fun y : Domain => I*y.1.2) (by fun_prop)
  have hz' : ContDiffAt ℝ ∞ (fun y : Domain => Oscillator.z y.1.2 (-3)) q := by
    unfold Oscillator.z; fun_prop
  simp only [Function.comp_def] at ht hl
  change ContDiffAt ℝ ∞ (mainTerm D) q ∧ ContDiffAt ℝ ∞ coeff q
  constructor
  · unfold mainTerm sample α β pulse
    simp only [div_eq_mul_inv]
    fun_prop (disch := first | exact hz | exact mul_ne_zero (by norm_num) hn)
  · unfold coeff shape gauge offset
    fun_prop

def region (L : ℝ) :=
  closedBall (0:Parameter) L ×ˢ closedBall (0:ℂ) (spanR L)

def control (D : Oscillator) (q : Domain) :=
  (coeff q, fderiv ℝ (mainTerm D) q)

theorem control_bound (hD : D.HolomorphicOnZone) (L : ℝ) :
    ∃ C > 0, ∀ᶠ y in 𝓝 ((0,2):ℝ × ℝ), ∀ v ∈ region L,
      ‖control D (y,v)‖ ≤ C ∧ DifferentiableAt ℝ (mainTerm D) (y,v) := by
  have hc (v : Parameter × ℂ) : ContinuousAt (control D) ((0,2),v) :=
    (sample_smooth hD v).2.continuousAt.prodMk
      ((sample_smooth hD v).1.continuousAt_fderiv (by simp))
  have hs : IsCompact (region L) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hh : ContinuousOn (fun v => control D ((0,2),v)) (region L) :=
    fun v _ => ((hc v).comp (f := fun a => ((0,2),a)) (by fun_prop)).continuousWithinAt
  obtain ⟨R,hr⟩ := hs.exists_bound_of_continuousOn hh
  refine ⟨|R|+1,by positivity,hs.eventually_forall_of_forall_eventually ?_⟩
  intro v hv
  have hd := (sample_smooth hD v).1.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  filter_upwards [(hc v).norm.eventually (gt_mem_nhds
    (show ‖control D ((0,2),v)‖ < |R|+1 by linarith [hr v hv,le_abs_self R])),
    hd.eventually (by simp)] with a ha hb
  exact ⟨ha.le,hb.differentiableAt (by simp)⟩

theorem uniform_sample (hD : D.HolomorphicOnZone) (L : ℝ) :
    ∃ C > 0, ∀ᶠ y in 𝓝 ((0,2):ℝ × ℝ), ∀ v ∈ region L,
      ‖coeff (y,v)‖ ≤ C ∧
      ‖mainTerm D (y,v) - mainTerm D ((0,2),v)‖ ≤ C*‖y-(0,2)‖ := by
  obtain ⟨C,hc,hh⟩ := control_bound hD L
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨C,hc,?_⟩
  filter_upwards [ball_mem_nhds ((0,2):ℝ × ℝ) hr] with y hy
  intro v hv
  refine ⟨(le_max_left _ _).trans (show ‖control D (y,v)‖ ≤ C from (ht hy v hv).1),?_⟩
  have hx : Convex ℝ (ball ((0,2):ℝ × ℝ) r ×ˢ region L) :=
    (convex_ball _ r).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have h := hx.norm_image_sub_le_of_norm_fderiv_le (f := mainTerm D) (𝕜 := ℝ)
    (s := ball ((0,2):ℝ × ℝ) r ×ˢ region L)
    (fun q hq => (ht hq.1 q.2 hq.2).2)
    (fun q hq => (le_max_right _ _).trans (show ‖control D q‖ ≤ C from (ht hq.1 q.2 hq.2).1))
    (show ((0,2),v) ∈ _ from ⟨mem_ball_self hr,hv⟩)
    (show (y,v) ∈ _ from ⟨hy,hv⟩)
  simpa [Prod.norm_def] using h

def Uniform (D : Oscillator) (j : ℤ) (e ν C L : ℝ) :=
  Window j e ν L ∧ ∀ B₀ C₀, tracks B₀ C₀ D → ∀ u ∈ closedBall (0:Parameter) L,
    ‖output B₀ C₀ e ν L u 0‖ ≤ C*e ∧
    ‖output B₀ C₀ e ν L u 1 - prediction D u‖ ≤ C*(e*logScale e)

theorem uniform (hD : D.HolomorphicOnZone) (hL : 0 < L) :
    ∃ C > 0, Small fun e => ∀ j ν, Base j e ν → Uniform D j e ν C L := by
  obtain ⟨C,hC,hs⟩ := uniform_sample hD L
  obtain ⟨M,hM,hj⟩ := hD.twisted_bound (max (spanR L) (max L C))
  obtain ⟨K,hK,ha⟩ := absolute_expansion hM
  refine ⟨2*C*K+C,by positivity,?_⟩
  filter_upwards [near hs,ha,window hL] with e h₁ h₂ h₃
  intro j ν h₀
  have hw := h₃ j ν h₀
  refine ⟨hw,?_⟩
  intro B₀ C₀ ht u hu
  let d := shift e ν L u
  obtain ⟨hh,hg⟩ := h₁ j ν h₀ (u,d) ⟨hu,(hw.patch.chosen hu).1⟩
  simp only [coeff,Prod.norm_def,max_le_iff] at hh
  have hb : ‖u.2‖ ≤ L := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hu
    exact hu.2
  have hj' : (twistAt D e u d).JetBound M := hj _ _ _
    ((hw.patch.norm_shift hu).trans (le_max_left _ _))
    (hb.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hh.2.2.trans ((le_max_right _ _).trans (le_max_right _ _)))
  apply hw.output_error ht hu (show d = _ from rfl) hj' (h₂ _ hj' ν h₀.freq) hh.1 hh.2.1
  unfold mainTerm at hg
  dsimp only at hg
  rw [sample_zero] at hg
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff,Real.norm_eq_abs,
    abs_of_pos h₀.pos,abs_of_nonneg (sub_nonneg.mpr h₀.near.1)]
  exact ⟨hw.root.le_log,h₀.near.2⟩

theorem plentiful (hD : D.HolomorphicOnZone) (hL : 0 < L) :
    ∃ C > 0, ∀ᶠ j : ℤ in atTop, ∃ e ν, Uniform D j e ν C L := by
  obtain ⟨C,hc,h⟩ := uniform hD hL
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℤ),Base.tiny h] with j hj hh
  obtain ⟨e,ν,hb⟩ := reference hj
  exact ⟨e,ν,hh _ _ hb j ν hb⟩

end Atlas
end Oscillator
end ReturnLaws
