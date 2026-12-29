module

public import Statement
public import Proofs.ZeroEarly

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Realization of all limiting sections by actual returns -/

namespace Oscillator
open Complex Metric
variable {D : Oscillator} {j : ℤ} {e ν p r s t K C L M R δ ξ τ : ℝ} {x y w z c u : ℂ}
namespace Atlas
variable {A σ η : ℝ}

theorem norm_identity_at (h : D.Slice M) {B₀ C₀ : Track} (ht : tracks B₀ C₀ D)
    (he : 0 < e) (ν : ℝ) (ht' : t ∈ Icc (2:ℝ) 4) :
    ‖D.Y e ν t‖ = Real.exp (-(t+3)/e) * ‖evolve B₀ C₀ (1/e) (1/e*ν) (t+1)‖ := by
  have hh := ht.unique (h.onLine he ν) (show t+1 ∈ Icc (-2:ℝ) 5 by
    constructor <;> linarith only [ht'.1,ht'.2])
  rw [hh,add_sub_cancel_right,shifted,norm_smul,norm_exp,← mul_assoc,← Real.exp_add]
  have hr : -(t+3)/e+(-(-1+I*(1+ν))*((t:ℂ)+3)/e).re = 0 := by
    simp [div_re,normSq_ofReal]
    field_simp
    ring
  rw [hr,Real.exp_zero,one_mul]

theorem continuous_observed (hD : D.Analytic) (w : ℂ) (ht : t ∈ Icc (2:ℝ) 4) :
    ∀ᶠ j in atTop, ContinuousOn (fun x => ‖observed D j x t‖) (closedBall w 1) := by
  obtain ⟨M,hm⟩ := hD.holomorphic.bound
  obtain ⟨B₀,C₀,hbc⟩ := hm.slice.tracks
  let H := fun a : Parameter => evolve B₀ C₀ a.1 a.2 (t+1)
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun a =>
    (evolve_smooth (y := a) (contDiffAt_const (c := B₀)) (contDiffAt_const (c := C₀))
      contDiffAt_fst contDiffAt_snd (t+1)).continuousAt
  filter_upwards [disk w] with j hd
  have hp (x) (hx : x ∈ closedBall w 1) : 0 < (parameters j x).1 := (hd x hx).2.1.1
  have hs : ContinuousOn (parameters j) (closedBall w 1) :=
    fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
  let Y := fun x => ((1:ℂ)/(parameters j x).1,(1:ℂ)/(parameters j x).1*(parameters j x).2)
  have hY : ContinuousOn Y (closedBall w 1) := by
    have he := continuous_ofReal.comp_continuousOn hs.fst
    have hv := continuous_ofReal.comp_continuousOn hs.snd
    have hh := (continuousOn_const (c := (1:ℂ))).div he (fun x hx =>
      ofReal_ne_zero.mpr (hp x hx).ne')
    exact hh.prodMk (hh.mul hv)
  have hh : ContinuousOn (fun x => Real.exp (-(t+3)/(parameters j x).1) * ‖H (Y x)‖)
      (closedBall w 1) :=
    (continuousOn_const.div hs.fst (fun x hx => (hp x hx).ne')).rexp.mul
      (hc.comp_continuousOn hY).norm
  exact hh.congr fun x hx => norm_identity_at hm.slice hbc (hp x hx) _ ht

theorem below (hD : D.Analytic) (hw : D.Center w) (ht : t ∈ Icc (2:ℝ) 4) :
    ∀ᶠ j in atTop, ∃ c ∈ closedBall w 1, ‖observed D j c t‖ < 1 := by
  obtain ⟨δ,hg⟩ := global hD hw
  obtain ⟨K,_,hf⟩ := families hD hw hg
  filter_upwards [hf] with j h
  obtain ⟨c,hr⟩ := h.jet.root (by linarith only [h.tiny])
  have hc := ball_subset_closedBall (h.near hr)
  obtain ⟨_,hq,he,hb⟩ := h.data _ hc
  have hu := hg.test _ ⟨hq.1,he⟩ _ hq.2.1
  have hh := hu.zero ((response_zero (a_ne hD) hq).mp hr.zero)
  have hi := hu.inside.mpr (hh.trans_lt (by linarith only [hb,h.tiny]))
  exact ⟨c,hc,hi t ⟨by linarith only [ht.1],ht.2⟩⟩

theorem realize (hD : D.Analytic) (hw : D.Center w) (ht : t ∈ Ioc (3:ℝ) 4) :
    ∀ᶠ j in atTop, ∃ x ∈ closedBall w 1, returns D j x t := by
  have ht' : t ∈ Icc (2:ℝ) 4 := ⟨by linarith only [ht.1],ht.2⟩
  have hx : dist (w+1) w = 1 := by rw [dist_eq_norm,add_sub_cancel_left,norm_one]
  have hx' := mem_closedBall.mpr hx.le
  obtain ⟨X,hX,hh⟩ := early hD hw hx
  filter_upwards [continuous_observed hD w ht',below hD hw ht',disk w,
    uniform_small w (readout hD),hh,hX.eventually_lt_const ht.1] with j hc hb hd hr hs hy
  obtain ⟨c,hc',hl⟩ := hb
  have hf (x) (hx : x ∈ closedBall w 1) := hr x hx _ (hd _ hx).2.1.2.1
  have hu : 1 < ‖observed D j (w+1) t‖ := (hf _ hx').later _ hs t ⟨hy,ht.2⟩
  obtain ⟨x,hx'',he⟩ := (convex_closedBall w 1).isPreconnected.intermediate_value hc' hx' hc
    (show (1:ℝ) ∈ _ from ⟨hl.le,hu.le⟩)
  exact ⟨x,hx'',(hf _ hx'').unit t ht' he⟩

theorem realize_limit {P : ℤ → ℂ} {X : ℤ → ℝ}
    (hp : ∀ᶠ j in atTop, P j ∈ closedBall w 1) (hl : Tendsto X atTop (𝓝 t))
    (hh : ∀ᶠ j in atTop, returns D j (P j) (X j)) : t ∈ D.Limits := by
  let E := fun j => (parameters j (P j)).1
  let V := fun j => (parameters j (P j)).2
  have he : Tendsto E atTop (𝓝[>] 0) := to_zero hp
  have hc : ∀ᶠ j in atTop, Coord j (P j) (E j) (V j) := by
    filter_upwards [hp,disk w] with j hj hd
    exact (hd _ hj).2.1
  have hnat := tendsto_natCast_atTop_atTop (R := ℤ)
  refine ⟨fun i => E i,fun i => V i,fun i => X i,he.comp hnat,hl.comp hnat,?_,?_⟩
  · filter_upwards [hnat.eventually hc,hnat.eventually hh] with i hq hx
    exact ⟨hq.2.1,hx⟩
  refine Asymptotics.isBigO_iff.mpr ⟨2*(1+‖w‖),?_⟩
  filter_upwards [hnat.eventually hc,hnat.eventually hp] with i hq hx
  rw [hq.detuning,norm_mul,norm_mul,Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hn : ‖(P i).re‖ ≤ 1+‖w‖ := by
    rw [Real.norm_eq_abs]
    have hh : dist (P i) w ≤ 1 := hx
    rw [dist_eq_norm] at hh
    linarith only [abs_re_le_norm (P i),hh,norm_le_norm_add_norm_sub' (P i) w]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg _)

theorem limits (D : Oscillator) (hD : D.Analytic) : D.Limits = Icc 3 4 := by
  refine Subset.antisymm (limits_le hD) ?_
  obtain ⟨w,hw⟩ := center hD
  intro t ht
  rcases ht.1.eq_or_lt with he|hl
  · subst t
    have hx : dist (w+1) w = 1 := by rw [dist_eq_norm,add_sub_cancel_left,norm_one]
    obtain ⟨X,hX,hh⟩ := early hD hw hx
    exact realize_limit (P := fun _ => w+1)
      (Eventually.of_forall fun _ => mem_closedBall.mpr hx.le) hX hh
  have h := realize hD hw (show t ∈ Ioc (3:ℝ) 4 from ⟨hl,ht.2⟩)
  let P := fun j => Classical.epsilon fun x => x ∈ closedBall w 1 ∧ returns D j x t
  have hp : ∀ᶠ j in atTop, P j ∈ closedBall w 1 ∧ returns D j (P j) t :=
    h.mono fun _ hj => Classical.epsilon_spec hj
  exact realize_limit (P := P) (hp.mono (fun _ hj => hj.1)) tendsto_const_nhds
    (hp.mono (fun _ hj => hj.2))

end Atlas
end Oscillator
end ReturnLaws
