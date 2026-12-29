module

public import Statement
public import Proofs.ClockLog

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integration by parts with a uniform error in the logarithmic derivative -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

def contribution (q f : ℝ → ℝ) (a b : ℝ) :=
  q b * f b - q a * f a - ∫ x in a..b, deriv q x * f x

structure Weight (q : ℝ → ℝ) (a b L : ℝ) : Prop where
  pos : 0 < L
  smooth : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 q x
  value : ∀ x ∈ Icc a b, |q x| ≤ L
  derivative : ∀ x ∈ Icc a b, |deriv q x| ≤ L

namespace Weight
variable {q f v₀ g₀ : ℝ → ℝ} (h : Weight q a b L)
include h

theorem mono (hi : Icc x y ⊆ Icc a b) : Weight q x y L :=
  ⟨h.pos,fun _ hx => h.smooth _ (hi hx),fun _ hx => h.value _ (hi hx),
    fun _ hx => h.derivative _ (hi hx)⟩

theorem cont : ContinuousOn q (Icc a b) :=
  fun _ hx => (h.smooth _ hx).continuousAt.continuousWithinAt

theorem deriv_cont : ContinuousOn (deriv q) (Icc a b) :=
  fun _ hx => (cd_deriv (h.smooth _ hx) (m := 1) (by norm_num)).continuousAt.continuousWithinAt

theorem parts (hab : a ≤ b) (hg : ContinuousOn g₀ (Icc a b))
    (hv : ∀ x ∈ Icc a b, g₀ x = q x * v₀ x)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x ∧ |deriv f x - v₀ x/e| ≤ e) :
    |(∫ x in a..b, g₀ x)/e - contribution q f a b| ≤ L*e*(b-a) := by
  rcases hab.eq_or_lt with hh|hl
  · subst b
    simp [contribution]
  have hc : ContinuousOn f (Icc a b) := fun _ hx => (hf _ hx).1.continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun x => deriv q x * f x) (Icc a b) := h.deriv_cont.mul hc
  let w := fun x => deriv q x*f x + g₀ x/e
  have hw : ContinuousOn w (Icc a b) := hh.add (hg.div_const e)
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      DifferentiableAt ℝ (q*f) x := ((h.smooth _ hx).differentiableAt (by simp)).mul (hf x hx).1
  have hp (x : ℝ) (hx : x ∈ Icc a b) : |deriv (q*f) x - w x/1| ≤ L*e := by
    rw [div_one,deriv_mul ((h.smooth _ hx).differentiableAt (by simp)) (hf _ hx).1]
    unfold w
    rw [hv _ hx,add_sub_add_left_eq_sub,mul_div_assoc,← mul_sub,abs_mul]
    exact mul_le_mul (h.value _ hx) (hf _ hx).2 (abs_nonneg _) h.pos.le
  have hr := primitive_error hl hw hd hp
  unfold w at hr
  rw [intervalIntegral.integral_add (hh.intervalIntegrable_of_Icc hl.le)
    ((hg.div_const e).intervalIntegrable_of_Icc hl.le),intervalIntegral.integral_div,div_one,
    Pi.mul_apply,Pi.mul_apply] at hr
  rw [abs_sub_comm,contribution]
  convert hr using 2
  ring

end Weight

theorem weights {F : ℝ → ℝ} (hc : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 F x) : ∃ L, Weight F a b L := by
  have hh : ContinuousOn F (Icc a b) := fun _ hx => (hc _ hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv F) (Icc a b) :=
    fun _ hx => (cd_deriv (hc _ hx) (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨U,hu⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨V,hv⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  exact ⟨max 1 (max U V),lt_max_of_lt_left zero_lt_one,hc,
    fun _ hx => (hu _ hx).trans (le_max_of_le_right (le_max_left _ _)),
    fun _ hx => (hv _ hx).trans (le_max_of_le_right (le_max_right _ _))⟩


def contributions (P : Timer s) (S : Shot s) (G : Graph s) (e d t : ℝ) :=
  contribution (P.Q S G) (logIn S e d) S.left S.D.P.b +
  contribution (P.Q S G) (logOut S e d) S.D.P.b (S.D.X t)

theorem difference_parts (P : Timer s) (G : Graph s) (S : Shot s) (e d x : ℝ) :
    G.integrandDiff S (P.observable G) e d x - G.integrandDiff S (P.g S G) e d x =
      P.Q S G x * G.differenceRate S e d x := by
  unfold integrandDiff observable g differenceRate
  ring

namespace Delay
variable (h : P.Delay S G r R Q T H)
include h

theorem weight : ∃ L, Weight (P.Q S G) S.left (S.D.X T) L :=
  weights (fun _ hx => h.setting.quotient _ (h.full hx))

theorem parts (hp : S.D.p = 1) :
    ∃ K > 0, Small fun e => ∀ t ∈ Icc (0:ℝ) T,
      |G.averaged S (P.observable G) e t - G.averaged S (P.g S G) e t -
        P.contributions S G e (S.target e t) t| ≤ K*e := by
  obtain ⟨L,hw⟩ := h.weight
  obtain ⟨_,_,_,_,hh⟩ := h.tracked.traces
  refine ⟨L*(S.D.X T-S.left),mul_pos hw.pos (sub_pos.mpr h.channel.total),?_⟩
  filter_upwards [h.setting.amplitude.difference h.tracked.allShots,
    h.setting.correction.difference h.tracked.allShots,h.tracked.static.shooting,hh]
    with e ha hg hs hv t ht
  have hc := h.channel.coord ht
  have hl := h.channel.left.le
  have hi : Icc S.left S.D.P.b ⊆ Icc S.left (S.D.X t) := Icc_subset_Icc_right hc.1
  have hu : Icc S.D.P.b (S.D.X t) ⊆ Icc S.left (S.D.X t) := Icc_subset_Icc_left hl
  have hm : ContinuousOn (fun x => G.integrandDiff S (P.observable G) e (S.target e t) x -
      G.integrandDiff S (P.g S G) e (S.target e t) x) (Icc S.left (S.D.X t)) :=
    (ha _ ht).sub (hg _ ht)
  have hr := hs.hit ht
  have hf := hv _ ht
  have h₁ := (hw.mono (Icc_subset_Icc_right h.channel.right.le)).parts hl (hm.mono hi)
    (fun x _ => difference_parts P G S e _ x) (fun _ hx => hf.log_in hp hr hc.1 hx)
  have h₂ := (hw.mono (Icc_subset_Icc hl hc.2)).parts hc.1 (hm.mono hu)
    (fun x _ => difference_parts P G S e _ x) (fun _ hx => hf.log_out hp h.strip hr ht hx)
  rw [averaged,averaged,← sub_div,← intervalIntegral.integral_sub
    ((ha _ ht).intervalIntegrable_of_Icc (h.channel.span ht).le)
    ((hg _ ht).intervalIntegrable_of_Icc (h.channel.span ht).le),
    ← intervalIntegral.integral_add_adjacent_intervals ((hm.mono hi).intervalIntegrable_of_Icc hl)
      ((hm.mono hu).intervalIntegrable_of_Icc hc.1),add_div,contributions,
    add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have he := hs.pos
  have hL := hw.pos
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 S.left) hL.le) he.le)
  ring_nf
  exact le_rfl

end Delay
end Timer
end ReturnLaws
