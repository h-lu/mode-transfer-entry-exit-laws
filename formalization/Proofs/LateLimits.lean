module

public import Statement
public import Proofs.LateSequence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Vanishing cost and the logarithmic inner scale -/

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

theorem Action.scale_diff (h : G.Action S T C) (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) :
    |G.I S t / e - Shot.β S.D*(t/S.w e)^S.D.n| ≤
      C*(t/S.w e)^S.D.n*t^S.power := by
  have hh := div_le_div_of_nonneg_right (h.expansion ht) he.le
  rw [div_pow,h.stage.w_pow he,← mul_div_assoc,← sub_div,abs_div,abs_of_pos he]
  exact hh.trans_eq (by ring)

theorem Action.scale_upper (h : G.Action S T C) (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) :
    G.I S t / e ≤ 2*Shot.β S.D*(t/S.w e)^S.D.n := by
  have hh := (h.diff_bounds (left_mem_Icc.mpr h.pos.le) ht ht.1).2
  rw [h.zero,zero_pow h.stage.n_pos.ne',sub_zero,sub_zero] at hh
  rw [div_pow,h.stage.w_pow he,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh he.le

namespace Sequence
variable (h : G.Sequence S T C K ε Δ τ)
include h

theorem inner_cost (ht : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      |logScale (Δ i) - G.I S (τ i)/ε i| ≤
        Real.log K + ((S.D.n-1:ℕ):ℝ) * (τ i/S.w (ε i)) := by
  have hv := ht.add (h.action.stage.w_tendsto.comp h.eps)
  rw [add_zero] at hv
  filter_upwards [h.coarse,h.actual,hv.eventually (gt_mem_nhds h.action.pos)] with i he hi hw
  rw [← hi.2]
  exact he.log_error h.asymptotic.pos hi.1 hw.le

theorem diverges (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun i => τ i/S.w (ε i)) atTop atTop := by
  have hs := logScale_tendsto.comp h.positive
  apply tendsto_atTop.mpr
  intro b
  let B := max b 1
  filter_upwards [h.inner_cost ht,h.eps_pos,h.actual,hs.eventually (eventually_gt_atTop
    (2*Shot.β S.D*B^S.D.n + Real.log K + ((S.D.n-1:ℕ):ℝ)*B))]
    with i hi he hu hv
  by_contra! hl
  have hh := hl.le.trans (le_max_left b 1)
  have hy := pow_le_pow_left₀ (div_nonneg hu.1.1 (S.w_pos he).le) hh S.D.n
  have hx := (h.action.scale_upper he (Ico_subset_Icc_self hu.1)).trans
    (mul_le_mul_of_nonneg_left hy (mul_pos zero_lt_two h.action.stage.β_pos).le)
  have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (S.D.n-1))
  change _ < logScale (Δ i) at hv
  unfold B at hv
  linarith only [hv,hm,hx,(abs_le.mp hi).2]

theorem power_log (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun i => logScale (Δ i) / (τ i/S.w (ε i))^S.D.n)
      atTop (𝓝 (Shot.β S.D)) := by
  let z := fun i => τ i/S.w (ε i)
  have hz : Tendsto z atTop atTop := h.diverges ht
  have hs := h.action.stage
  have hn : S.D.n-1 ≠ 0 := by have := hs.regular.order; omega
  have h₁ := ((tendsto_pow_atTop hs.n_pos.ne').comp hz).const_div_atTop (Real.log K)
  have h₂ := ((tendsto_pow_atTop hn).comp hz).const_div_atTop ((S.D.n-1:ℕ):ℝ)
  have h₃ := (ht.rpow_const (p := S.power) (Or.inr hs.power_pos.le)).const_mul C
  rw [Real.zero_rpow hs.power_pos.ne',mul_zero] at h₃
  have hh := (h₁.add h₂).add h₃
  rw [zero_add,zero_add] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [h.inner_cost ht,h.eps_pos,h.actual,hz.eventually (eventually_gt_atTop 0)]
    with i hi he hu hp
  have h₀ := h.action.scale_diff he (Ico_subset_Icc_self hu.1)
  have ht' := (abs_sub_le (logScale (Δ i)) (G.I S (τ i)/ε i)
    (Shot.β S.D*z i^S.D.n)).trans (add_le_add hi h₀)
  have hh' := div_le_div_of_nonneg_right ht' (pow_pos hp S.D.n).le
  have hq := pow_pos hp S.D.n
  rw [← abs_of_pos hq,← abs_div,abs_of_pos hq,sub_div,mul_div_cancel_right₀ _ hq.ne'] at hh'
  rw [Real.norm_eq_abs]
  refine hh'.trans_eq ?_
  simp only [Function.comp_apply]
  change (Real.log K + ((S.D.n-1:ℕ):ℝ) * z i + C * z i ^ S.D.n * τ i ^ S.power) /
    z i ^ S.D.n = _
  rw [show z i ^ S.D.n = z i ^ (S.D.n-1) * z i by rw [← pow_succ,hs.succ]]
  field_simp

theorem logarithmic (hc : Tendsto (fun i => -ε i*Real.log (Δ i)) atTop (𝓝 0)) :
    Tendsto (fun i => τ i / (S.w (ε i) *
      (logScale (Δ i) / Shot.β S.D) ^ (1/(S.D.n:ℝ)))) atTop (𝓝 1) := by
  have hs := h.action.stage
  have top := h.power_log (h.to_zero hc)
  have hh := (tendsto_const_nhds (x := Shot.β S.D)).div top hs.β_pos.ne'
  rw [div_self hs.β_pos.ne'] at hh
  have hu := hh.rpow_const (p := (S.D.n:ℝ)⁻¹) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hu
  apply hu.congr'
  filter_upwards [h.eps_pos,h.actual,
    (logScale_tendsto.comp h.positive).eventually (eventually_gt_atTop (0:ℝ))]
    with i he hi hl
  have hz := div_nonneg hi.1.1 (S.w_pos he).le
  have hb := hs.β_pos
  change 0 < logScale (Δ i) at hl
  rw [Pi.div_apply,div_div_eq_mul_div,mul_comm,← div_div_eq_mul_div _ _ (Shot.β S.D),
    Real.div_rpow (pow_nonneg hz _) (div_nonneg hl.le hb.le),
    Real.pow_rpow_inv_natCast hz hs.n_pos.ne',one_div]
  ring

end Sequence

theorem Asymptotic.limits (h : G.Asymptotic S T C K) : G.Limits S T := by
  intro e d he Δ cost hd
  obtain ⟨τ,hτ,hh⟩ := h.select (d₀ := d) he hd
  refine ⟨τ,hh,?_,hτ.infinite⟩
  intro a ha hc
  refine ⟨hτ.finite ha hc,?_⟩
  rintro rfl
  exact hτ.logarithmic hc

end Graph
end ReturnLaws
