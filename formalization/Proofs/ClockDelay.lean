module

public import Statement
public import Proofs.ClockSetting

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A single family of late shots for the clock limits -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

structure Delay (P : Timer s) (S : Shot s) (G : Graph s) (r R Q T H : ℝ) : Prop where
  setting : P.Setting S G r R Q
  tracked : G.Tracked S r T H
  timed : S.Timed T

theorem Setting.delays (h : P.Setting S G r R Q) (hn : Even S.D.n) :
    ∃ H > 0, Small fun T => P.Delay S G r R Q T H := by
  obtain ⟨H,hH,hh⟩ := h.layout.tracked hn
  refine ⟨H,hH,?_⟩
  filter_upwards [hh,h.timed] with T ht hu
  exact ⟨h,ht,hu.2⟩

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem stage : S.Stage := h.tracked.stage
theorem strip : G.Strip S r T := h.tracked.strip
theorem channel : G.Channel S r T H := h.tracked.channel
theorem radius : 0 < r := h.tracked.localGraph.1
theorem feed : 0 < S.D.c := h.strip.shape.pos
theorem even : Even S.D.n := h.tracked.static.even
theorem upper : S.D.X T ≤ S.right := h.channel.upper
theorem size : 0 < Q := h.setting.tube.pos
theorem full (hx : x ∈ Icc S.left (S.D.X T)) : x ∈ Icc S.left S.right :=
  Icc_subset_Icc_right h.upper hx

theorem cases :
    ∃ C ξ K L B A, Small fun e => ∀ t ∈ Icc (0:ℝ) T, S.Timing T e (S.target e t) C ξ K L B A := by
  obtain ⟨C,ξ,K,L,B,A,hh⟩ := h.timed _ allowed
  obtain ⟨_,_,hs⟩ := h.tracked.static.shots allowed
  refine ⟨C,ξ,K,L,B,A,?_⟩
  filter_upwards [hh,hs] with e he hu t ht
  exact he _ (hu.2.1.2.2 _ ht).2.1

theorem lengths :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) T, 0 < S.length e (S.target e t) := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h.cases
  exact hh.mono fun _ he _ ht => (he _ ht).scale.pos

theorem length_limit {U : Set ℝ} (hu : U ∈ 𝓝[>] (0:ℝ)) :
    Small fun e => ∀ t ∈ Icc (0:ℝ) T, S.length e (S.target e t) ∈ U := by
  obtain ⟨_,_,hs⟩ := h.tracked.static.shots allowed
  have hl := (h.stage.length_tendsto allowed.enlarge) hu
  have hv : Small fun e => ∀ d, Wide trivialAllowance e d → S.length e d ∈ U :=
    (heights_iff (P := fun e d => S.length e d ∈ U)).mp hl
  filter_upwards [hv,hs] with e he hh t ht
  exact he _ (hh.2.1.2.2 _ ht).2.1

theorem cut_away (B : ℝ) :
    Small fun e => ∀ t ∈ Icc (0:ℝ) T,
      (S.D.P.b-S.left)/2 ≤ S.cutPoint e (S.target e t) B - S.left := by
  have hi : Tendsto (fun l : ℝ => -(B*l)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ScaleLimit.id_zero.const_mul B).neg
  have hz := (h.stage.X_tendsto.comp hi).sub_const S.left
  have hp := hz.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr h.channel.left)))
  exact (h.length_limit hp).mono (fun _ he _ ht => (he _ ht).le)

theorem readings :
    Small fun e => ∀ t ∈ Icc 0 T, P.Reading S R Q e (S.target e t) t := by
  filter_upwards [h.tracked.static.shooting,
    ScaleLimit.id_zero.eventually (gt_mem_nhds h.setting.tube.radius)] with e he hR t ht
  exact ⟨h.stage,h.setting.tube,h.setting.small,⟨he.pos,hR.le⟩,he.hit ht⟩

theorem late : G.LateLaw S r T := by
  obtain ⟨_,_,hr⟩ := h.setting.layout.route
  exact h.tracked.late hr

theorem response (hp : S.D.p = 1) :
    ∃ K, G.Response S (P.g S G) r T H K := by
  obtain ⟨K,hk⟩ := h.setting.vanish hp
  exact ⟨K,h.channel.response h.tracked.localGraph (fun _ hx => hk _ (h.full hx))
    (h.setting.correction.restrict (Icc_subset_Icc_right h.upper))⟩

end Delay
end Timer
end ReturnLaws
