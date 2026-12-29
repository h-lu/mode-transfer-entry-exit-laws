module

public import Statement
public import Proofs.ClockParts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Bounds for the incoming logarithm up to the contact point -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
open Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph

theorem Stage.log_base (h : S.Stage) :
    Tendsto (fun e => S.w (e*logScale e)*logScale e) (𝓝[>] 0) (𝓝 0) := by
  have hn := one_div_pos.mpr h.n_cast
  have hh := ((length_log_small S.D.n).pow (S.D.n+1)).rpow_const (.inr hn.le)
  rw [zero_pow (by omega : S.D.n + 1 ≠ 0),Real.zero_rpow hn.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [ScaleLimit.pos,logScale_tendsto.eventually (eventually_ge_atTop 0)] with e he hl
  rw [mul_pow,length_pow _ he,pow_succ,mul_comm (logScale e ^ _),← mul_assoc,
    Real.mul_rpow (by positivity) (by positivity),one_div,
    Real.pow_rpow_inv_natCast hl h.n_pos.ne',w,one_div]

theorem scale_target_log (he : 0 < e) (hd : d ∈ Icc (e^2) (1/e^2)) :
    |Real.log d| ≤ 2*logScale e := by
  have hi := pow_pos he 2
  have ha := Real.log_le_log hi hd.1
  have hb := Real.log_le_log (hi.trans_le hd.1) hd.2
  rw [Real.log_pow] at ha
  rw [one_div,Real.log_inv,Real.log_pow] at hb
  push_cast at ha hb
  rw [logScale_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Density.log_in (h : S.Density e d x C) (hp : S.D.p = 1) :
    logIn S e d x = -Real.log (S.W e d x) := by
  rw [logIn,Shot.W,hp,pow_one,Real.log_div h.size.ne' h.amplitude.1.ne',neg_sub]

namespace Timing
variable (h : S.Timing T e d C ξ K L B A)
include h

theorem log_early (hp : S.D.p = 1) (ht : S.Hit e d t)
    (hx : x ∈ Icc S.left (S.cutPoint e d B)) :
    |logIn S e d x| ≤ 2*((S.edge+S.front C K)*e) := by
  have hi := Icc_subset_Icc_right (h.stage.span h.cut_mem).2 hx
  obtain ⟨u,hu,rfl⟩ := h.stage.cover hi
  have hv := (h.stage.mono.le_iff_le hu h.cut_mem).mp hx.2
  have hd := h.sample.density _ (.inl ht) _ (Icc_subset_Icc_right (h.split ht).2 hx)
  rw [hd.log_in hp,abs_neg]
  have hm := (h.sample.mono.monotone hv).trans (h.scale.mass_edge h.height h.feed h.cut)
  have hh := abs_le.mp (h.toBand.initial_error (.inl ht)
    ⟨hu.1,hv.trans (h.toPrepared.early ht).le⟩ hv)
  have hw : |S.stock e d u-1| ≤ (S.edge+S.front C K)*e :=
    abs_le.mpr ⟨by linarith only [hh.1,hm],by linarith only [hh.2,hm,h.sample.mass_pos u]⟩
  exact (ScaleLimit.log_near h.close hw).2

theorem cut_in : S.cutPoint e d B ∈ Icc S.left S.D.P.b := by
  refine ⟨(h.stage.span h.cut_mem).1,?_⟩
  have hx := h.stage.mono.monotoneOn h.cut_mem ⟨neg_nonpos.mpr h.stage.length.le,h.stage.length.le⟩ (neg_nonpos.mpr h.toBand.width.le)
  rwa [h.stage.coord.2.1] at hx


theorem cut_span (hd : d ∈ Icc (e^2) (1/e^2)) :
    S.D.P.b - S.cutPoint e d B ≤ (3*K*B)*S.w (e*logScale e) := by
  have hh := h.chart.base _ h.cut_mem
  rw [abs_neg,abs_of_pos h.toBand.width] at hh
  unfold cutPoint
  linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.scale.base_range hd).2 h.cut.pos.le) h.toComparison.K_pos.le]

theorem cut_action (hd : d ∈ Icc (e^2) (1/e^2)) (hu : |u| ≤ B*S.length e d) :
    |S.D.α*u^S.D.n/e| ≤ 3*|S.D.α| * B^S.D.n*logScale e := by
  have he := h.eps
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu S.D.n
  rw [mul_pow,h.scale.eq] at hv
  rw [abs_div,abs_of_pos he,abs_mul,abs_pow]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) he.le).trans
  have hh := scale_target_log he hd
  apply (div_le_iff₀ he).mpr
  have hb := h.cut.pos
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ |S.D.α| * B^S.D.n*e by positivity)]

end Timing

def incomingCost (S : Shot s) (B A : ℝ) :=
  |Real.log 2|+|Real.log S.δ|+2+A+3*|S.D.α| * B^S.D.n

namespace Timing
variable (h : S.Timing T e d C ξ K L B A)
include h

theorem log_cost_pos : 0 < S.incomingCost B A := by
  have := h.cut.pos
  have := h.pos
  unfold incomingCost
  positivity

theorem log_cut (hp : S.D.p = 1) (ht : S.Hit e d t) (ht₀ : 0 ≤ t)
    (hd : d ∈ Icc (e^2) (1/e^2)) (hx : x ∈ Icc (S.cutPoint e d B) S.D.P.b) :
    |logIn S e d x| ≤ S.incomingCost B A*logScale e := by
  have hz : (0:ℝ) ∈ Icc (-S.T₁) S.T₁ := ⟨neg_nonpos.mpr h.stage.length.le,h.stage.length.le⟩
  rw [← h.stage.coord.2.1] at hx
  obtain ⟨u,hu,rfl⟩ := h.stage.coord.cover h.cut_mem hz (neg_nonpos.mpr h.toBand.width.le) hx
  have hi : u ∈ Icc (-S.T₁) S.T₁ := ⟨h.cut_mem.1.trans hu.1,hu.2.trans hz.2⟩
  have hv := hu.2.trans ht₀
  have he := h.sample.density _ (.inl ht) _
    ⟨(h.stage.span hi).1,h.stage.mono.monotoneOn hi (Ioc_subset_Icc_self ht.1) hv⟩
  have hw := h.toBand.stock_range (.inl ht) ⟨hi.1,hv⟩
  have ha := h.cut_action hd (abs_le.mpr ⟨hu.1,hu.2.trans h.toBand.width.le⟩)
  have hr := h.modulation _ hi
  have hδ := h.stage.pos
  have hD := h.height
  have hm := Real.log_nonpos he.amplitude.1.le he.amplitude.2
  have h₁ := le_mul_of_one_le_right
    (show 0 ≤ |Real.log 2|+|Real.log S.δ|+A from by have := h.pos; positivity) h.scale.log
  have h₂ := mul_nonneg (show 0 ≤ 3*|S.D.α| * B^S.D.n from by have := h.cut.pos; positivity)
    (zero_le_one.trans h.scale.log)
  have h₃ := abs_le.mp (scale_target_log h.eps hd)
  change |logIn S e d (S.D.X u)| ≤ _
  apply abs_le.mpr
  constructor
  · rw [he.log_in hp,neg_le_neg_iff]
    apply (Real.log_le_log hw.1 hw.2).trans
    unfold incomingCost
    linarith only [h₁,h₂,abs_nonneg (Real.log S.δ),h.pos,h.scale.log,le_abs_self (Real.log 2)]
  rw [logIn,(h.sample.ray.size hi hD).2,Real.log_mul (mul_pos (mul_pos hδ hD) hr.1).ne'
    (Real.exp_pos _).ne',Real.log_exp,Real.log_mul (mul_pos hδ hD).ne' hr.1.ne',
    Real.log_mul hδ.ne' hD.ne']
  unfold incomingCost
  linarith only [hm,h₁,h₃.1,(abs_le.mp ha).1,(abs_le.mp hr.2.2).1,neg_le_abs (Real.log S.δ),
    abs_nonneg (Real.log 2)]

end Timing
end Shot
end ReturnLaws
