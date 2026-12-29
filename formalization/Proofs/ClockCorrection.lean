module

public import Statement
public import Proofs.ClockOutgoing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The complete bounded part of the clock correction -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}

def finitePart (P : Timer s) (S : Shot s) (G : Graph s) (t : ℝ) :=
  G.L S (P.g S G) t +
    P.Q S G (S.D.X t) * (Real.log (G.level S (S.D.X t)) -
      ∫ z in S.D.P.b..S.D.X t, S.D.P.transport z) -
    ∫ z in S.D.P.b..S.D.X t, P.interior S G z

def jump (P : Timer s) (S : Shot s) (G : Graph s) (e t : ℝ) :=
  P.Q S G S.D.P.b * Real.log (S.δ * S.target e t)

theorem correction_eq (P : Timer s) (S : Shot s) (G : Graph s) (e t : ℝ) :
    P.correction S G e t = P.finitePart S G t - P.jump S G e t := by
  unfold correction finitePart jump
  dsimp
  ring

theorem pieces (P : Timer s) (G : Graph s) (hs : S.Stage) (e t : ℝ) :
    P.contributions S G e (S.target e t) t + P.jump S G e t =
      P.Q S G (S.D.X t) * logOut S e (S.target e t) (S.D.X t) -
      (∫ z in S.D.P.b..S.D.X t, P.outgoing S G e t z) -
      initialTerm (P.Q S G) S e (S.target e t) := by
  unfold contributions contribution initialTerm outgoing jump
  rw [log_link hs]
  ring

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem slope_cont : ContinuousOn (fun t => P.Q S G (S.D.X t)) (Icc 0 T) := by
  obtain ⟨_,hw⟩ := h.weight
  exact hw.cont.comp h.strip.X_cont (fun _ ht => ⟨(h.channel.span ht).le,(h.strip.coord ht).2⟩)

theorem finite_cont (hp : S.D.p = 1) : ContinuousOn (P.finitePart S G) (Icc 0 T) := by
  obtain ⟨_,hr⟩ := h.response hp
  have hh := h.strip.level_cont.log (fun _ ht => (h.strip.levels _ (h.strip.coord ht)).pos.ne')
  exact (hr.rates.L_continuous.add (h.slope_cont.mul
    (hh.sub h.strip.transport_cont))).sub h.interior_cont

theorem initial_limit (hp : S.D.p = 1) (hh : G.HitSeq S r T H ε₀ τ₀ t) :
    Tendsto (fun i => initialTerm (P.Q S G) S (ε₀ i) (AtHit S ε₀ τ₀ i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hh.eps.eventually (h.initial hp (half_pos hη)),hh.range] with i hi ht
  rw [Real.dist_eq,sub_zero]
  exact (hi _ ht).trans_lt (half_lt_self hη)


theorem after_jump (hp : S.D.p = 1) (hh : G.HitSeq S r T H ε₀ τ₀ t) :
    Tendsto (fun i => P.extra S G (ε₀ i) (τ₀ i) + P.jump S G (ε₀ i) (τ₀ i)) atTop
      (𝓝 (P.finitePart S G t)) := by
  obtain ⟨_,hr⟩ := h.response hp
  have hg : Tendsto (fun i => G.averaged S (P.g S G) (ε₀ i) (τ₀ i)) atTop
      (𝓝 (G.L S (P.g S G) t)) := hr.integral_limit hh.run
  have hq := (h.slope_cont t hh.time).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hh.tendsto,hh.range⟩)
  have hf := ((hg.add (hq.mul (h.log_final hh))).sub (h.outgoing_limit hp hh)).sub
    (h.initial_limit hp hh)
  rw [sub_zero] at hf
  have hv : Tendsto (fun i => G.averaged S (P.g S G) (ε₀ i) (τ₀ i) +
        (P.contributions S G (ε₀ i) (AtHit S ε₀ τ₀ i) (τ₀ i) +
          P.jump S G (ε₀ i) (τ₀ i))) atTop (𝓝 (P.finitePart S G t)) := by
    apply hf.congr
    intro i
    dsimp only [Function.comp_apply,AtHit]
    rw [pieces P G h.stage]
    ring
  obtain ⟨K,_,hk⟩ := h.parts hp
  obtain ⟨C,_,hc⟩ := h.average
  refine limit_by_error (C := C+K) hv hh.eps ?_
  filter_upwards [hh.eps.eventually hk,hh.eps.eventually hc,hh.range] with i hi he ht
  rw [add_mul]
  apply le_trans _ ((add_le_add (he _ ht) (hi _ ht)))
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  unfold AtHit
  congr 1
  ring

theorem constant_formula (hp : S.D.p = 1) (htol : 0 < tol) :
    Small fun e => ∀ t ∈ Icc 0 T, |P.extra S G e t - P.correction S G e t| ≤ tol := by
  apply uniform_interval
  intro ε τ t ht he hi hu
  have hh : G.HitSeq S r T H ε τ t := ⟨h.tracked,he,Eventually.of_forall hi,ht,hu⟩
  have hv := (h.after_jump hp hh).sub ((h.finite_cont hp _ ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,hh.range⟩))
  rw [sub_self] at hv
  filter_upwards [hv.abs.eventually (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < tol))]
    with i hx
  rw [correction_eq]
  refine le_trans (le_of_eq ?_) hx.le
  dsimp only [Function.comp_apply]
  congr 1
  ring

end Delay
end Timer
end ReturnLaws
