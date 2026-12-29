module

public import Statement
public import Proofs.ClockTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Pulling a truncated integral back by the contact chart -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

def firstCoord (S : Shot s) (e : ℝ) := -S.T₁/S.w e

theorem first_le (S : Shot s) (he : 0 < e) :
    S.firstCoord e ≤ b ↔ -S.T₁ ≤ S.w e*b := div_le_iff₀' (S.w_pos he)

theorem to_time (S : Shot s) (he : 0 < e) (hu : u ∈ Icc (S.firstCoord e) b) :
    S.w e*u ∈ Icc (-S.T₁) (S.w e*b) :=
  ⟨(S.first_le he).mp hu.1,mul_le_mul_of_nonneg_left hu.2 (S.w_pos he).le⟩

theorem point_first (S : Shot s) (he : 0 < e) : S.point e (S.firstCoord e) = S.left := by
  rw [point,firstCoord,mul_div_cancel₀ _ (S.w_pos he).ne']
  rfl

theorem Stage.first_eventually (hs : S.Stage) (u : ℝ) :
    Small fun e => S.firstCoord e < u := by
  filter_upwards [ScaleLimit.pos,(hs.scaled_null u).eventually
    (lt_mem_nhds (neg_lt_zero.mpr hs.length))] with e he ht
  exact (div_lt_iff₀' (S.w_pos he)).mpr ht

theorem Stage.point_deriv (hs : S.Stage) (hu : S.w e*u ∈ Icc (-S.T₁) S.T₁) :
    HasDerivAt (S.point e) (S.jac e u*S.w e) u := by
  have hd := ((hs.coord.1.at_point hu).differentiableAt (by simp)).hasDerivAt
  simpa only [mul_one] using! hd.comp u ((hasDerivAt_id' u).const_mul (S.w e))

theorem Stage.jac_cont (hs : S.Stage) (hu : S.w e*u ∈ Icc (-S.T₁) S.T₁) :
    ContinuousAt (S.jac e) u :=
  (cd_deriv (hs.coord.1.at_point hu) (m := 0) (by simp)).continuousAt.comp
    (f := fun z => S.w e*z) (continuousAt_const.mul continuousAt_id)

end Shot

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}
variable {ε₀ τ₀ : ℕ → ℝ}
variable {Φ : Surface ℝ}

theorem Test.scaled_cont (ht : Test S Φ r T K κ) (hv : G.Traverse S r T H e d t)
    (hb : S.w e*b ∈ Icc (-S.T₁) t) :
    ContinuousOn (scaledTest G S Φ e d) (Icc (S.firstCoord e) b) := by
  have hs := hv.channel.stage
  have hi := hv.channel.strip.time hv.time
  have hh := fun u (hu : u ∈ Icc (S.firstCoord e) b) =>
    Icc_subset_Icc_right hb.2 (S.to_time hv.eps hu)
  have hj : ContinuousOn (S.jac e) (Icc (S.firstCoord e) b) :=
    fun _ hu => (hs.jac_cont (Icc_subset_Icc_right hi.2 (hh _ hu))).continuousWithinAt
  have hp : ContinuousOn (S.point e) (Icc (S.firstCoord e) b) :=
    fun _ hu => (hs.point_deriv (Icc_subset_Icc_right hi.2 (hh _ hu))).continuousAt.continuousWithinAt
  exact hj.mul (((ht.continuous hv).comp hp (fun _ hu => hs.point_in hi (hh _ hu))).div_const _)

theorem substitute (hs : S.Stage) (he : 0 < e)
    (hb : S.w e*b ∈ Icc (-S.T₁) S.T₁) (G : Graph s) (Φ : Surface ℝ) (d : ℝ) :
    segment G S Φ e d S.left (S.point e b) =
      ∫ u in Ioc (S.firstCoord e) b, scaledTest G S Φ e d u := by
  have ha := (S.first_le he).mpr hb.1
  have hu (u) (hx : u ∈ Icc (S.firstCoord e) b) := Icc_subset_Icc_right hb.2 (S.to_time he hx)
  have hc : ContinuousOn (S.point e) (uIcc (S.firstCoord e) b) := by
    rw [uIcc_of_le ha]
    exact fun _ hx => (hs.point_deriv (hu _ hx)).continuousAt.continuousWithinAt
  have hd (u) (hx : u ∈ Ioo (min (S.firstCoord e) b) (max (S.firstCoord e) b)) :
      HasDerivAt (S.point e) (S.jac e u*S.w e) u ∧ 0 ≤ S.jac e u*S.w e := by
    rw [min_eq_left ha,max_eq_right ha] at hx
    have hh := hu _ (Ioo_subset_Icc_self hx)
    exact ⟨hs.point_deriv hh,mul_nonneg (hs.coord.2.2.2.2 _ hh).2.1.le (S.w_pos he).le⟩
  rw [segment,← S.point_first he,← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      hc (fun _ hx => (hd _ hx).1) (fun _ hx => (hd _ hx).2),← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [Function.comp_apply]
  rw [scaledTest,S.volume_scale he]
  have := S.w_pos he
  field_simp

end Timer
end ReturnLaws
