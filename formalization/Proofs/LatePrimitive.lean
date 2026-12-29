module

public import Statement
public import Proofs.LateTracked

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Integrating the renormalized logarithmic derivative with a uniform error -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

theorem primitive_error {f : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (he : ∀ x ∈ Icc a b, |deriv f x - g x/e| ≤ C) :
    |f b - f a - (∫ x in a..b, g x)/e| ≤ C*(b-a) := by
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hab.le] at hc
  have hf : ContinuousOn f (Icc a b) := fun _ hx => (hd _ hx).continuousAt.continuousWithinAt
  have ht (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => f t - (∫ z in a..t, g z)/e) (deriv f x - g x/e) x := by
    have hu := Ioo_subset_Icc_self hx
    have hw := intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hu))
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact (hd _ hu).hasDerivAt.sub (hw.div_const e)
  obtain ⟨x,hx,hq⟩ := exists_hasDerivAt_eq_slope _ _ hab (hf.sub (hc.div_const e)) ht
  have hb := he _ (Ioo_subset_Icc_self hx)
  rw [hq,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at hb
  simpa only [Pi.sub_apply,intervalIntegral.integral_same,zero_div,sub_zero,sub_right_comm] using hb

def baseRate (G : Graph s) (S : Shot s) (x : ℝ) := G.h S 0 x (G.branch S x)

theorem Static.base_eq (h : G.Static S r T) (hx : x ∈ Ioc S.D.P.b (S.D.X T)) :
    G.baseRate S x = G.unstable S x + S.D.p*S.D.P.lam x := by
  obtain ⟨_,_,_,_,hh,_⟩ := h.branch.2.2.2.2.2.2.2
  have hz := (hh _ hx).1.2.2.2.2.2.2.2.2.2.2.2
  unfold baseRate
  linarith only [hz]


namespace Tracked
variable (h : G.Tracked S r T H)
include h

theorem base_cont : ContinuousOn (G.baseRate S) (Icc S.left (S.D.X T)) := by
  intro x hx
  have hp := h.response.choose_spec.vanish x hx
  have hv := (hp.smooth _ (h.channel.column hx).mem).continuousAt.tendsto.comp
    ((continuousAt_id (x := x)).prodMk (h.channel.continuous _ hx))
  exact (show ContinuousAt (G.baseRate S) x from hv).continuousWithinAt

theorem base_integral (ht : t ∈ Icc 0 T) :
    (∫ x in S.left..S.D.X t, G.baseRate S x) =
      G.I S t + S.D.p*S.D.P.S (S.D.X t) := by
  have hx := h.strip.coord ht
  have hc := h.base_cont
  have ha := (hc.mono (Icc_subset_Icc_right h.channel.right.le)).intervalIntegrable_of_Icc (μ := volume)
    h.channel.left.le
  have hs := Icc_subset_Icc h.channel.left.le hx.2
  have hb := (hc.mono hs).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hz : EqOn (G.baseRate S) (fun _ => 0) (uIcc S.left S.D.P.b) := by
    rw [uIcc_of_le h.channel.left.le]
    intro x hi
    rw [baseRate,branch_zero G S hi.2,h_zero]
  have hl : IntervalIntegrable S.D.P.lam volume S.D.P.b (S.D.X t) :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1 fun _ hi =>
      (h.channel.lam _ (hs hi)).continuousAt.continuousWithinAt
  have hu := (h.static.branch.2.1.mono
    (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have he (x : ℝ) (hi : x ∈ uIoc S.D.P.b (S.D.X t)) :
      G.baseRate S x = G.unstable S x + S.D.p*S.D.P.lam x := by
    rw [uIoc_of_le hx.1] at hi
    exact h.static.base_eq ⟨hi.1,hi.2.trans hx.2⟩
  have hd (x : ℝ) (hi : x ∈ uIcc S.D.P.b (S.D.X t)) :
      HasDerivAt S.D.P.S (S.D.P.lam x) x := by
    rw [uIcc_of_le hx.1] at hi
    exact (h.stage.regular.data (h.stage.subset (Icc_subset_Icc
      h.stage.ordered h.channel.upper (hs hi)))).2.2
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb,intervalIntegral.integral_congr hz,
    intervalIntegral.integral_zero,zero_add,
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hi => he _ hi),
    intervalIntegral.integral_add hu (hl.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hl,h.stage.regular.value,sub_zero,I]

end Tracked


def removed (G : Graph s) (S : Shot s) (e t : ℝ) :=
  Real.log (quotientJ S e (S.target e t) (S.D.X t)) -
    (G.I S t + S.D.p*S.D.P.S (S.D.X t))/e - G.averaged S (G.h S) e t

theorem Tracked.removed_error (h : G.Tracked S r T H) :
    Small fun e => ∀ t ∈ Icc 0 T,
      |G.removed S e t - Real.log (quotientJ S e (S.target e t) S.left)| ≤
        (S.D.X T-S.left)*e := by
  obtain ⟨ρ,hρ,B,_,hv⟩ := h.response.choose_spec.expansion
  obtain ⟨C,_,ξ,_,ht⟩ := h.traces
  filter_upwards [ht,h.static.shooting,ScaleLimit.id_zero.eventually (gt_mem_nhds hρ)]
    with e he hs hr t hh
  have hu := he t hh
  have hit : S.StopAt e (S.target e t) t := .inl (hs.hit hh)
  let g := fun x => G.h S e x (S.m e (S.target e t) x)
  have hxt := h.channel.span hh
  have hi : Icc S.left (S.D.X t) ⊆ Icc S.left (S.D.X T) := Icc_subset_Icc_right (h.channel.coord hh).2
  have hc : ContinuousOn g (Icc S.left (S.D.X t)) := by
    intro x hx
    have hd := (hu.regular hit hx).continuousAt
    have hw := hv.slice_at ⟨hs.pos.le,hr.le⟩ (hi hx) (member (hu.bounded hit hx))
    exact (show ContinuousAt g x from hw.continuousAt.tendsto.comp
      ((continuousAt_id (x := x)).prodMk hd)).continuousWithinAt
  have hp := primitive_error hxt hc (fun _ hx => hu.diff_log hit hx) (fun _ hx => hu.log_error hit hx)
  have hf : G.averaged S (G.h S) e t =
      ((∫ x in S.left..S.D.X t, g x) - (G.I S t + S.D.p*S.D.P.S (S.D.X t)))/e := by
    unfold averaged
    rw [← h.base_integral hh,← intervalIntegral.integral_sub
      (hc.intervalIntegrable_of_Icc hxt.le)
      ((h.base_cont.mono hi).intervalIntegrable_of_Icc hxt.le)]
    rfl
  rw [removed,hf,sub_div]
  convert hp.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (h.channel.coord hh).2 _) hs.pos.le)) using 2
  ring


end Graph
end ReturnLaws
