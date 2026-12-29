module

public import Statement
public import Proofs.ContactProfile

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The physical height and the modulation in the canonical coordinate -/

open Asymptotics
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}

theorem center_lift (P : Contact d) :
    Real.exp (-(∫ t in P.b..P.v, P.transport t)) = P.lift P.b := by
  rw [lift,intervalIntegral.integral_symm,neg_neg]

namespace Regular
variable (h : P.Regular n)
include h

theorem center_Z (e : ℝ) : P.Z e P.b = P.Y e P.b := by simp [Z,h.value]

theorem height_value (he : P.D e ≠ 0) (δ : ℝ) :
    P.height δ e = |P.D e| / δ * ‖P.scaled e P.b‖ := by
  rw [height,← h.center_Z,P.Z_norm he]
  ring

theorem center_limit (hc : P.Controlled) :
    Tendsto (fun e => ‖P.scaled e P.b‖) (𝓝[>] 0) (𝓝 (P.lift P.b)) := by
  intro s hs
  have ht := (h.norm_close hc h.span 0).limit.eventually (eventually_mem_set.mpr hs)
  exact ht.curry.mono fun _ he => he.self_of_nhds

theorem height_log (hc : P.Controlled) (hδ : 0 < δ) :
    Tendsto (fun e => e * Real.log (P.height δ e)) (𝓝[>] 0) (𝓝 0) := by
  have h₀ := h.center_limit hc
  have h₁ := ((hc.2.2.sub (ScaleLimit.id_zero.mul_const (Real.log δ))).add
    (ScaleLimit.id_zero.mul (h₀.log (P.lift_pos _).ne')))
  simp only [zero_mul,sub_zero,add_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [hc.2.1,h₀.eventually (lt_mem_nhds (P.lift_pos _))] with e he hn
  rw [h.height_value he,Real.log_mul (div_ne_zero (abs_pos.mpr he).ne' hδ.ne') hn.ne',
    Real.log_div (abs_pos.mpr he).ne' hδ.ne',mul_add,mul_sub]

theorem height_est (hc : P.Controlled) (hδ : 0 < δ) :
    ∃ C > 0, Small fun e =>
      0 < P.height δ e ∧ |P.height δ e / (|P.D e| / δ * P.lift P.b) - 1| ≤ C*e := by
  obtain ⟨K,hK,hb⟩ := tube_bound (h.norm_close hc h.span 0).value
  have hl := P.lift_pos P.b
  have ht : Small fun e => ‖‖P.scaled e P.b‖ - P.lift P.b‖ ≤ K*e :=
    hb.curry.mono fun _ h' => h'.self_of_nhds
  refine ⟨K / P.lift P.b,by positivity,?_⟩
  filter_upwards [hc.2.1,ht,(h.center_limit hc).eventually (lt_mem_nhds hl)] with e he ht' hp
  have hd := div_pos (abs_pos.mpr he) hδ
  rw [h.height_value he,mul_div_mul_left _ _ hd.ne']
  refine ⟨mul_pos hd hp,?_⟩
  rw [div_sub_one hl.ne',abs_div,abs_of_pos hl,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using ht') hl.le

theorem form (hδ : 0 < δ) (ht : P.Coordinate n T (P.X n))
    (hb : 0 < ‖P.Y e P.b‖) (hx : x ∈ Icc (-T) T) :
    ‖P.Y e (P.X n x)‖ =
    δ * P.height δ e * P.R n e x * Real.exp (P.α n*x^n/e) := by
  rw [P.Y_norm,(ht.2.2.2.2 _ hx).2.2,height,R,modulation,h.center_Z]
  field_simp


theorem R_close (hc : P.Controlled) (ht : P.Coordinate n T (P.X n))
    (hx : x ∈ Icc (-T) T) (j : ℕ) :
    JetClose j (P.R n) (fun t => P.reference (P.X n t)) x :=
  (h.modulation_close hc (ht.2.2.2.2 x hx).1 j).precomp (ht.1.at_point hx)

theorem height (hc : P.Controlled) (hδ : 0 < δ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) (j : ℕ) :
    ∃ C > 0, Small fun e => P.Height n j δ T C e := by
  have h₀ : (0:ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hp : Small fun e => ∀ t ∈ Icc (-T) T, 0 < ‖P.Y e (P.X n t)‖ := by
    apply compact_tube isCompact_Icc
    intro t hx
    have h₁ := h.positive hc (ht.2.2.2.2 t hx).1
    have h₂ := (ht.1.at_point hx).continuousAt.tendsto
    have hh : Tendsto (fun z : ℝ × ℝ => (z.1,P.X n z.2)) (tube t) (tube (P.X n t)) :=
      tendsto_fst.prodMk (h₂.comp tendsto_snd)
    exact (hh.eventually h₁).mono fun _ hz => hz.2.1
  obtain ⟨A,hA,ha⟩ := h.height_est hc hδ
  obtain ⟨B,_,hb⟩ := jet_uniform (neg_lt_self hT) fun _ hx => h.R_close hc ht hx j
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ScaleLimit.pos,hc.2.1,ha,hb,hp] with e he hd h₁ h₂ h₃
  have hy : 0 < ‖P.Y e P.b‖ := by simpa only [ht.2.1] using h₃ _ h₀
  refine ⟨mul_pos (div_pos (abs_pos.mpr hd) hδ) (Real.exp_pos _),h₁.1,?_,?_,?_,
    h₂.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)⟩
  · rw [P.center_lift]
    exact h₁.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
  · rw [R,ht.2.1,modulation,h.center_Z,div_self hy.ne']
  · intro t hx
    refine ⟨?_,h.form hδ ht hy hx⟩
    rw [R,modulation,h.center_Z,Z,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact div_pos (mul_pos (Real.exp_pos _) (h₃ _ hx)) hy

end Regular
end Contact
end ReturnLaws
