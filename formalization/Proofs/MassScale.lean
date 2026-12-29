module

public import Statement
public import Proofs.MassLogSlope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform small-parameter limits under the height allowance -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def heights (ω₀ : ℝ → ℝ) : Filter (ℝ × ℝ) :=
  comap Prod.fst (𝓝[>] 0) ⊓ 𝓟 {z | RangeD ω₀ z.1 z.2}

theorem heights_iff {P : ℝ → ℝ → Prop} :
    (∀ᶠ z in heights ω₀, P z.1 z.2) ↔ Small fun e => ∀ d, RangeD ω₀ e d → P e d := by
  rw [heights,eventually_inf_principal,eventually_comap]
  constructor
  · intro h
    exact h.mono fun e he d hd => he (e,d) rfl hd
  intro h
  filter_upwards [h] with e he
  rintro ⟨x,y⟩ rfl hy
  exact he y hy

theorem heights_fst (ω₀ : ℝ → ℝ) : Tendsto Prod.fst (heights ω₀) (𝓝[>] 0) :=
  tendsto_comap.mono_left inf_le_left

theorem heights_mem (ω₀ : ℝ → ℝ) : ∀ᶠ z in heights ω₀, RangeD ω₀ z.1 z.2 :=
  heights_iff.mpr (Eventually.of_forall fun _ _ hd => hd)

theorem heights_wide (ω₀ : ℝ → ℝ) : ∀ᶠ z in heights ω₀, Wide ω₀ z.1 z.2 := by
  filter_upwards [heights_mem ω₀,(heights_fst ω₀).eventually ScaleLimit.pos,
    (logScale_tendsto.comp (heights_fst ω₀)).eventually (eventually_ge_atTop 0)]
    with z hz he hl
  exact ⟨hz.1,hz.2.trans (le_add_of_nonneg_right (by change 0 ≤ logScale z.1 at hl; positivity))⟩

theorem log_size : Tendsto (fun e => e * logScale e) (𝓝[>] 0) (𝓝 0) := by
  simpa only [logScale_eq,mul_neg,neg_zero] using ScaleLimit.log_small.neg

theorem length_pos (S : Shot s) (he : 0 < e) (hl : 1 ≤ logScale e) (d : ℝ) :
    0 < S.length e d :=
  Real.rpow_pos_of_pos (mul_pos he (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hl)
    (abs_nonneg _))) _

theorem error_lower (S : Shot s) (hx : 0 ≤ x) : x ≤ S.errorAt x := by
  unfold errorAt
  apply le_add_of_nonneg_right
  split <;> positivity

namespace Stage
variable (h : S.Stage)
include h

theorem length_power (he : 0 < e) (hl : 1 ≤ logScale e) (d : ℝ) :
    S.length e d ^ S.D.n = e*(logScale e + |Real.log d|) := by
  have := zero_lt_one.trans_le hl
  rw [Shot.length,one_div,Real.rpow_inv_natCast_pow (by positivity) h.n_pos.ne']

theorem length_tendsto (hω : Allowance ω₀) :
    Tendsto (fun z => S.length z.1 z.2) (heights ω₀) (𝓝[>] 0) := by
  have hf := heights_fst ω₀
  have he := hf.eventually ScaleLimit.pos
  have hl := hf.eventually (logScale_tendsto.eventually (eventually_ge_atTop 1))
  have hd : Tendsto (fun z => z.1*|Real.log z.2|) (heights ω₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω.2.comp hf) ?_ ?_
    · filter_upwards [he] with z hz
      positivity
    filter_upwards [he,heights_mem ω₀] with z hz hr
    have hh := hr.2
    rwa [abs_mul,abs_of_pos hz] at hh
  have ht := (log_size.comp hf).add hd
  rw [add_zero] at ht
  have hn := one_div_pos.mpr h.n_cast
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh := ht.rpow_const (.inr hn.le)
    rw [Real.zero_rpow hn.ne'] at hh
    exact hh.congr fun z => by simp only [Function.comp_apply,Shot.length,mul_add]
  filter_upwards [he,hl] with z hz h₁
  exact S.length_pos hz h₁ _


theorem error_limit : Tendsto S.errorAt (𝓝[>] 0) (𝓝 0) := by
  have hp := h.power_pos
  have hs := ScaleLimit.id_zero.rpow_const (p := S.power) (.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hs
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero hp).abs
  rw [abs_zero] at hl
  by_cases hj : S.D.p = 1
  · have hh := (ScaleLimit.id_zero.add hs).add hl
    rw [add_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [ScaleLimit.pos] with x hx
    rw [errorAt,ite_eq_left hj,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx S.power)]
    ring
  have hh := ScaleLimit.id_zero.add hs
  rw [add_zero] at hh
  exact hh.congr fun x => by rw [errorAt,ite_eq_right hj,add_zero,mul_one]

theorem E_tendsto (hω : Allowance ω₀) :
    Tendsto (fun z => S.E z.1 z.2) (heights ω₀) (𝓝 0) :=
  h.error_limit.comp (h.length_tendsto hω)

theorem E₀_tendsto : Tendsto S.E₀ (𝓝[>] 0) (𝓝 0) := by
  have hl : Allowance (fun _ => 0) := ⟨Eventually.of_forall fun _ => le_rfl,tendsto_const_nhds⟩
  have ht : Tendsto (fun e : ℝ => (e,(1:ℝ))) (𝓝[>] 0) (heights (fun _ => 0)) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,?_⟩
    exact tendsto_principal.mpr (Eventually.of_forall fun e => ⟨one_pos,by simp⟩)
  unfold E₀ w
  simpa only [Function.comp_def,E,Shot.length,Real.log_one,abs_zero,add_zero] using
    (h.E_tendsto hl).comp ht

theorem power_mul (hx : 0 ≤ x) : (x^S.power)^S.D.p = x^(S.D.n-1) := by
  rw [← Real.rpow_mul_natCast hx,power,div_mul_cancel₀ _ h.p_cast.ne',
    ← Nat.cast_one (R := ℝ),← Nat.cast_sub h.n_pos,Real.rpow_natCast]

end Stage

structure Scale (S : Shot s) (e d : ℝ) : Prop where
  stage : S.Stage
  eps : 0 < e
  log : 1 ≤ logScale e
  small : S.length e d ≤ 1

theorem Stage.scales (h : S.Stage) (hω : Allowance ω₀) :
    ∀ᶠ z in heights ω₀, S.Scale z.1 z.2 := by
  filter_upwards [(heights_fst ω₀).eventually ScaleLimit.pos,
    (heights_fst ω₀).eventually (logScale_tendsto.eventually (eventually_ge_atTop 1)),
    (h.length_tendsto hω).eventually (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one))] with z hp hl hs
  exact ⟨h,hp,hl,hs.le⟩


namespace Scale
variable (h : S.Scale e d)
include h

theorem pos : 0 < S.length e d := S.length_pos h.eps h.log _
theorem branch : 0 < S.length e d ^ S.power := Real.rpow_pos_of_pos h.pos _
theorem eq : S.length e d ^ S.D.n = e*(logScale e + |Real.log d|) :=
  h.stage.length_power h.eps h.log _

theorem lower : e ≤ S.length e d ^ S.D.n := by
  rw [h.eq]
  exact le_mul_of_one_le_right h.eps.le (h.log.trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem inner : S.w e ≤ S.length e d :=
  le_of_pow_le_pow_left₀ h.stage.n_pos.ne' h.pos.le ((h.stage.w_pow h.eps).le.trans h.lower)

theorem eps_le : e ≤ S.length e d :=
  h.lower.trans (pow_le_of_le_one h.pos.le h.small h.stage.n_pos.ne')

theorem unit : e ≤ 1 := h.eps_le.trans h.small
theorem le_E : S.length e d ≤ S.E e d := S.error_lower h.pos.le
theorem E_pos : 0 < S.E e d := h.pos.trans_le h.le_E
theorem branch_le_E : S.length e d ^ S.power ≤ S.E e d := by
  apply le_add_of_nonneg_of_le h.pos.le
  apply le_mul_of_one_le_right h.branch.le
  exact le_add_of_nonneg_right (by split <;> positivity)

theorem prev_le : S.length e d ^ (S.D.n-1) ≤ S.length e d :=
  pow_le_of_le_one h.pos.le h.small h.stage.prev.ne'

theorem eps_prev : e ≤ S.length e d ^ (S.D.n-1) :=
  h.lower.trans (pow_le_pow_of_le_one h.pos.le h.small (Nat.sub_le _ _))

theorem small_branch : S.length e d ^ S.power ≤ 1 :=
  Real.rpow_le_one h.pos.le h.small h.stage.power_pos.le

theorem ratio : (S.length e d / S.w e)^S.D.n = logScale e + |Real.log d| := by
  rw [div_pow,h.stage.w_pow h.eps,h.eq,mul_div_cancel_left₀ _ h.eps.ne']

end Scale
end Shot
end ReturnLaws
