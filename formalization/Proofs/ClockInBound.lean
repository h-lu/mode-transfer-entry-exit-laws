module

public import Statement
public import Proofs.ClockIncoming

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform vanishing of the two incoming contributions -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

def initialTerm (q : ℝ → ℝ) (S : Shot s) (e d : ℝ) :=
  q S.left*logIn S e d S.left +
  ∫ x in S.left..S.D.P.b, deriv q x * logIn S e d x

theorem Weight.integral {q f : ℝ → ℝ} (hw : Weight q a b N)
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, |f x| ≤ L) :
    |∫ x in a..b, deriv q x * f x| ≤ N*L*(b-a) := by
  rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  intro x hx
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hw.derivative _ (Ioc_subset_Icc_self hx)) (hf _ (Ioc_subset_Icc_self hx))
    (abs_nonneg _) hw.pos.le

theorem Weight.initial {q : ℝ → ℝ} (hw : Weight q S.left S.D.P.b N)
    (hp : S.D.p = 1) (ht : S.Hit e d t) (ht₀ : 0 ≤ t)
    (hd : d ∈ Icc (e^2) (1/e^2)) (h : S.Timing T e d C ξ K L B A)
    (he : |logIn S e d S.left| ≤ 2*e) (hc : ContinuousOn (logIn S e d) (Icc S.left S.D.P.b)) :
    |initialTerm q S e d| ≤
      (2*N + 2*N*|S.edge+S.front C K| * (S.D.P.b-S.left))*e +
      (N*S.incomingCost B A*(3*K*B))*(S.w (e*logScale e)*logScale e) := by
  have h₀ := h.stage.left_mem.2.le
  have hl : Icc S.left (S.cutPoint e d B) ⊆ Icc S.left S.D.P.b := Icc_subset_Icc_right h.cut_in.2
  have hu : Icc (S.cutPoint e d B) S.D.P.b ⊆ Icc S.left S.D.P.b := Icc_subset_Icc_left h.cut_in.1
  have hm : ContinuousOn (fun x => deriv q x * logIn S e d x) (Icc S.left S.D.P.b) :=
    hw.deriv_cont.mul hc
  have hf : |q S.left*logIn S e d S.left| ≤ N*(2*e) := by
    rw [abs_mul]
    exact mul_le_mul (hw.value _ (left_mem_Icc.mpr h₀)) he (abs_nonneg _) hw.pos.le
  have hi := (hw.mono hl).integral h.cut_in.1 (fun _ hx => h.log_early hp ht hx)
  have hj := (hw.mono hu).integral h.cut_in.2 (fun _ hx => h.log_cut hp ht ht₀ hd hx)
  rw [initialTerm,← intervalIntegral.integral_add_adjacent_intervals
    ((hm.mono hl).intervalIntegrable_of_Icc h.cut_in.1)
    ((hm.mono hu).intervalIntegrable_of_Icc h.cut_in.2),← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    ((add_le_add hf hi).trans ?_)) (hj.trans ?_))
  · have hN := hw.pos
    have hε := h.eps
    have ha := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_abs_self (S.edge+S.front C K)) hε.le) two_pos.le) hN.le)
      (sub_nonneg.mpr h.cut_in.1)
    apply (add_le_add le_rfl ha).trans
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right h.cut_in.2 S.left) (by positivity))).trans_eq (by ring)
  have hN := hw.pos
  have ha := h.log_cost_pos
  have hl' := zero_le_one.trans h.scale.log
  exact (mul_le_mul_of_nonneg_left (h.cut_span hd) (by positivity)).trans_eq (by ring)


theorem Delay.initial (h : P.Delay S G r R Q T H) (hp : S.D.p = 1) (hε : 0 < tol) :
    Small fun e => ∀ t ∈ Icc 0 T, |initialTerm (P.Q S G) S e (S.target e t)| ≤ tol := by
  obtain ⟨C,ξ,K,L,B,A,hh⟩ := h.cases
  obtain ⟨N,hw⟩ := h.weight
  obtain ⟨_,_,_,_,hv⟩ := h.tracked.traces
  have hm := hw.mono (Icc_subset_Icc_right h.channel.right.le)
  have ha := (ScaleLimit.id_zero.const_mul
    (2*N + 2*N*|S.edge+S.front C K| * (S.D.P.b-S.left))).add
    (h.stage.log_base.const_mul (N*S.incomingCost B A*(3*K*B)))
  rw [mul_zero,mul_zero,add_zero] at ha
  filter_upwards [h.tracked.static.shooting,hh,hv,ha.eventually (gt_mem_nhds hε),
    ScaleLimit.id_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with e hs ht hv' ha' he t hi
  have hr := hs.hit hi
  exact (hm.initial hp hr hi.1 (hs.thresholds.choose_spec.2.2 _ hi).1 (ht _ hi)
    ((hv' _ hi).log_in_small he.le) (fun _ hx =>
      ((hv' _ hi).log_in hp hr (h.channel.coord hi).1 hx).1.continuousAt.continuousWithinAt)).trans
      ha'.le

end Timer
end ReturnLaws
