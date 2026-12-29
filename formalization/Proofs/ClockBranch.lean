module

public import Statement
public import Proofs.ClockScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Scaling the nonzero equilibrium on both sides of contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

theorem positive_root_limit {E : Type} {l : Filter E} {f : E → ℝ} (hp : 0 < p)
    (hf : ∀ᶠ i in l, 0 ≤ f i)
    (hh : Tendsto (fun i => f i^p) l (𝓝 b)) :
    Tendsto f l (𝓝 (b^(1/(p:ℝ)))) := by
  have ht := hh.rpow_const (p := 1/(p:ℝ)) (Or.inr (by positivity))
  refine ht.congr' ?_
  filter_upwards [hf] with i hi
  rw [one_div,Real.pow_rpow_inv_natCast hi hp.ne']

theorem Stage.branch_root (hs : S.Stage) (hc : 0 < S.D.c) (hu : 0 < u) :
    ((S.D.n:ℝ)*|S.D.α| * u^(S.D.n-1) / S.D.c)^(1/(S.D.p:ℝ)) = S.branchModel u := by
  rw [branchModel,max_eq_left hu.le,mul_div_right_comm,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast u,
    ← Real.rpow_mul hu.le,Nat.cast_sub hs.n_pos,Nat.cast_one,power,div_eq_mul_one_div
      ((S.D.n:ℝ)-1) (S.D.p:ℝ)]

theorem Stage.inner_rate (hs : S.Stage) (hn : Even S.D.n) (u : ℝ) :
    Small fun e => S.D.P.lam (S.point e u) * S.jac e u =
      -((S.D.n:ℝ)*|S.D.α| * u^(S.D.n-1))*S.height e^S.D.p := by
  filter_upwards [(hs.scaled_null u).eventually (hs.rate_identity hn),ScaleLimit.pos] with e hr he
  rw [point,jac,hr,mul_pow,S.height_w he,hs.power_mul (S.w_pos he).le]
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

theorem inner_positive (hu : 0 < u) :
    Small fun e => S.point e u ∈ Ioc S.D.P.b (S.D.X T) := by
  filter_upwards [ScaleLimit.pos,(h.stage.scaled_null u).eventually (gt_mem_nhds h.strip.pos),
    h.stage.scaled_inside u] with e he ht hi
  have ha := mul_pos (S.w_pos he) hu
  exact ⟨h.stage.X_gt ⟨ha,hi.2⟩,(h.strip.coord ⟨ha.le,ht.le⟩).2⟩

theorem root_limit (hu : 0 < u) :
    Tendsto (fun e => G.branch S (S.point e u)/S.height e) (𝓝[>] 0) (𝓝 (S.branchModel u)) := by
  rw [← h.stage.branch_root h.feed hu]
  refine positive_root_limit h.stage.p_pos ?_ ?_
  · filter_upwards [h.inner_positive hu,ScaleLimit.pos] with e hx he
    exact (div_pos (h.strip.positive _ hx) (S.height_pos he)).le
  have hc := (h.strip.shape.coeff_limit.comp (h.stage.point_limit u)).mul (h.stage.jac_limit u)
  rw [mul_one] at hc
  refine (tendsto_const_nhds.div hc h.feed.ne').congr' ?_
  filter_upwards [h.inner_positive hu,ScaleLimit.pos,h.stage.scaled_inside u,
    h.stage.inner_rate h.even u] with e hx he ht hr
  have hh := h.strip.column _ (Ioc_subset_Icc_self hx)
  have hv := hh.zero (h.strip.positive _ hx)
  rw [growth] at hv
  have ha := eq_neg_of_add_eq_zero_left hv
  have hj : 0 < S.jac e u := (h.stage.coord.2.2.2.2 _ ht).2.1
  have hk := hh.toPositive.coeff_pos hh.mem
  have hl := S.height_pos he
  rw [ha] at hr
  dsimp only [Function.comp_apply]
  rw [Pi.div_apply,div_pow,div_eq_div_iff (mul_pos hk hj).ne' (pow_pos hl _).ne']
  linarith only [hr]

theorem branch_limit (u : ℝ) :
    Tendsto (fun e => G.branch S (S.point e u)/S.height e) (𝓝[>] 0) (𝓝 (S.branchModel u)) := by
  rcases le_or_gt u 0 with hu|hu
  · rw [branchModel,max_eq_right hu,Real.zero_rpow h.stage.power_pos.ne',mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.stage.scaled_inside u,ScaleLimit.pos] with e hi he
    have hx := h.stage.mono.monotoneOn hi h.stage.zero_in
      (mul_nonpos_of_nonneg_of_nonpos (S.w_pos he).le hu)
    rw [h.stage.coord.2.1] at hx
    rw [point,branch_zero _ _ hx,zero_div]
  exact h.root_limit hu

end Delay
end Timer
end ReturnLaws
