module

public import Statement
public import Proofs.ClockCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Quadratic feedback and the coefficient of the leading logarithm -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem height_w (S : Shot s) (he : 0 < e) : S.height e = S.w e ^ S.power := by
  rw [height,w,← Real.rpow_mul he.le]
  congr 1
  ring

def scaledHeight (S : Shot s) (e d : ℝ) := S.δ*d / S.height e

theorem Stage.scaled_pos (h : S.Stage) (he : 0 < e) (hd : 0 < d) :
    0 < S.scaledHeight e d := div_pos (mul_pos h.pos hd) (S.height_pos he)

theorem Stage.scaled_mass (h : S.Stage) (he : 0 < e) (d t : ℝ) :
    S.mass e d t = (S.D.p:ℝ)*S.D.c*S.scaledHeight e d^S.D.p*S.J (t/S.w e) := by
  rw [mass,h.G_height he,factor,scaledHeight,div_pow,div_pow,mul_pow]
  ring

theorem Stage.log_mass (h : S.Stage) (hp : S.D.p = 1) (hc : 0 < S.D.c)
    (he : 0 < e) (hd : 0 < d) (t : ℝ) :
    Real.log (S.δ*d) + S.power * logScale (S.w e) =
      Real.log (S.mass e d t) - Real.log (S.D.c) - Real.log (S.J (t/S.w e)) := by
  have hh := h.scaled_pos he hd
  rw [h.scaled_mass he,hp,Nat.cast_one,one_mul,pow_one,
    Real.log_mul (mul_pos hc hh).ne' (h.J_pos _).ne',Real.log_mul hc.ne' hh.ne',
    scaledHeight,Real.log_div (mul_pos h.pos hd).ne' (S.height_pos he).ne',
    S.height_w he,Real.log_rpow (S.w_pos he),logScale_eq]
  ring

end Shot

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem mass_near :
    Small fun e => ∀ t ∈ Icc 0 T, |Real.log (S.mass e (S.target e t) t)| ≤ 1 := by
  apply uniform_interval
  intro ε τ t _ he hi _
  have hh := (h.tracked.static.mass_limit he (Eventually.of_forall hi)).log one_ne_zero
  rw [Real.log_one] at hh
  exact (hh.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))).mono (fun _ hh => hh.le)

theorem scaled_log (hp : S.D.p = 1) :
    ∃ K > 0, Small fun e => ∀ t ∈ Icc 0 T,
      |Real.log (S.δ * S.target e t) + S.power * logScale (S.w e)| ≤ K := by
  refine ⟨1+|Real.log S.D.c|+(|Real.log (S.J 0)|+|Real.log S.Jinf|),by positivity,?_⟩
  filter_upwards [h.mass_near,h.tracked.static.shooting] with e hm hs t ht
  rw [h.stage.log_mass hp h.feed hs.pos (hs.target_pos ht)]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add (hm _ ht) le_rfl)) ?_
  have ha := h.stage.J_mono.monotone (div_nonneg ht.1 (S.w_pos hs.pos).le)
  have hb := h.stage.J_lt h.even (t/S.w e)
  have hc := Real.log_le_log (h.stage.J_pos _) ha
  have hd := Real.log_le_log (h.stage.J_pos _) hb.le
  exact abs_le.mpr ⟨by linarith only [hc,neg_le_abs (Real.log (S.J 0)),abs_nonneg (Real.log S.Jinf)],
    by linarith only [hd,le_abs_self (Real.log S.Jinf),abs_nonneg (Real.log (S.J 0))]⟩


theorem leading (e t : ℝ) :
    P.extra S G e t - S.power * P.slope S S.D.P.b / S.D.c * logScale (S.w e) =
      (P.extra S G e t - P.correction S G e t) + P.finitePart S G t -
      P.Q S G S.D.P.b * (Real.log (S.δ * S.target e t) + S.power * logScale (S.w e)) := by
  rw [correction_eq,jump,Timer.Q,h.setting.origin.germ.leading]
  ring

theorem quadratic (hp : S.D.p = 1) : P.Quadratic S G r T := by
  obtain ⟨_,hr⟩ := h.response hp
  obtain ⟨K,hK,hk⟩ := h.scaled_log hp
  obtain ⟨N,hn⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.finite_cont hp)
  refine ⟨?_,h.interior_integrable,h.setting.correction.restrict
    (Icc_subset_Icc h.channel.left.le h.upper),hr.rates.division,
    1 + |N| + |P.Q S G S.D.P.b| * K,by positivity,?_⟩
  · intro x hx
    exact ⟨(h.strip.column x hx).toPositive.coeff_pos (left_mem_Icc.mpr h.radius.le),
      (h.setting.quotient x (Icc_subset_Icc h.channel.left.le h.upper hx)).differentiableAt
        (by simp)⟩
  intro tol htol
  filter_upwards [hk,h.constant_formula hp (lt_min htol one_pos)] with e he hv t ht
  have hh := le_min_iff.mp (hv _ ht)
  refine ⟨?_,hh.1⟩
  rw [h.leading]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add hh.2
    ((hn t ht).trans (le_abs_self _)))) (mul_le_mul_of_nonneg_left (he _ ht) (abs_nonneg _))

end Delay
end Timer
end ReturnLaws
