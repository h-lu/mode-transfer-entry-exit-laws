module

public import Statement
public import Proofs.MassThreshold

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform relative accuracy on the entire exact threshold curve -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def multiple (S : Shot s) : ℝ := 3+(3:ℝ)^S.power

namespace Scale
variable (h : S.Scale e d)
include h

theorem base : 0 < S.w (e*logScale e) :=
  S.w_pos (mul_pos h.eps (one_pos.trans_le h.log))

theorem base_range (hd : d ∈ Icc (e^2) (1/e^2)) :
    S.w (e*logScale e) ≤ S.length e d ∧ S.length e d ≤ 3*S.w (e*logScale e) := by
  have he := h.eps
  have hi : 0 < e^2 := by positivity
  have hu := hi.trans_le hd.1
  have ha := Real.log_le_log hi hd.1
  have hb := Real.log_le_log hu hd.2
  rw [Real.log_pow] at ha
  rw [one_div,Real.log_inv,Real.log_pow] at hb
  push_cast at ha hb
  have hh : |Real.log d| ≤ 2*logScale e := by
    rw [logScale_eq]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := mul_pos he (one_pos.trans_le h.log)
  constructor
  · apply le_of_pow_le_pow_left₀ h.stage.n_pos.ne' h.pos.le
    rw [h.eq,h.stage.w_pow hp]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) he.le
  apply le_of_pow_le_pow_left₀ h.stage.n_pos.ne' (mul_pos (by norm_num) h.base).le
  rw [mul_pow,h.eq,h.stage.w_pow hp]
  exact le_trans (b := 3*(e*logScale e))
    (by linarith only [mul_le_mul_of_nonneg_left hh he.le])
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) h.stage.n_pos.ne') hp.le)

theorem error_base (hd : d ∈ Icc (e^2) (1/e^2)) : S.E e d ≤ S.multiple * S.E₀ e := by
  obtain ⟨hl,hu⟩ := h.base_range hd
  let w := S.w (e*logScale e)
  have hw : 0 < w := h.base
  have ha : S.surcharge (S.length e d) ≤ S.surcharge w := by
    unfold surcharge
    split
    · rw [abs_of_nonpos (Real.log_nonpos h.pos.le h.small),
        abs_of_nonpos (Real.log_nonpos hw.le (hl.trans h.small))]
      exact add_le_add le_rfl (neg_le_neg (Real.log_le_log hw hl))
    exact le_rfl
  have hb : S.length e d^S.power ≤ (3:ℝ)^S.power*w^S.power :=
    (Real.rpow_le_rpow h.pos.le hu h.stage.power_pos.le).trans_eq
      (Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hw.le)
  have hs := mul_le_mul hb ha (zero_le_one.trans (S.surcharge_ge _)) (by positivity)
  have hi := (one_pos.trans_le (S.surcharge_ge w))
  change S.length e d+S.length e d^S.power*S.surcharge (S.length e d) ≤
    (3+(3:ℝ)^S.power)*(w+w^S.power*S.surcharge w)
  change S.length e d ≤ 3*w at hu
  linarith only [hu,hs,mul_pos (show 0 < (3:ℝ)^S.power by positivity) hw,
    mul_pos (Real.rpow_pos_of_pos hw S.power) hi]

end Scale

theorem Stage.mass_tune (h : S.Stage) (he : 0 < e) (d t : ℝ) :
    S.mass e d t =
      d^S.D.p / (e^(1-1/(S.D.n:ℝ))/(S.factor*S.J (t/S.w e))) := by
  rw [mass,h.G_height he,div_pow,h.height_pow he,div_div_eq_mul_div]
  ring

theorem IntervalLaw.curve (h : S.IntervalLaw T (enlarged ω₀) C ξ K L B)
    (hω : Allowance ω₀) (hn : Even S.D.n) :
    ∃ A > 0, Small fun e => S.Thresholds T ω₀ e ∧ S.Tune T e A := by
  let A := S.accuracy C K L B * S.multiple
  refine ⟨max 1 A,one_pos.trans_le (le_max_left _ _),?_⟩
  have hf := h.stage.factor_pos h.feedback
  filter_upwards [(heights_iff (P := fun e d => S.Prepared T e d C ξ K L B)).mp h.uniform,hω.1,ScaleLimit.pos,
    ScaleLimit.id_zero.eventually_lt_const zero_lt_one,
    ScaleLimit.mul_small (S.factor*S.Jinf) (show (0:ℝ) < 1/2 by norm_num),
    ScaleLimit.mul_small 2 (mul_pos hf (h.stage.J_pos 0))]
    with e hp hω' he hs hlow hhigh
  obtain ⟨ha,hw⟩ := base_wide he hω' hs.le
  have hg : S.Sweep T ω₀ e C ξ := ⟨h.stage,he,h.length,ha,hw,fun d hd => (hp d hd).sample,
    (hp _ (hw _ (left_mem_Icc.mpr ha))).low hn hlow,
    (hp _ (hw _ (right_mem_Icc.mpr ha))).high hhigh⟩
  refine ⟨hg.thresholds,?_⟩
  intro t ht
  have hy := hp _ (hg.target_wide ht)
  have hd := mul_pos hf (h.stage.J_pos (t/S.w e))
  have hm := hy.toBand.hit_mass (hg.actual ht) (.inl hn)
  rw [h.stage.mass_tune he] at hm
  refine ⟨hd,div_pos (Real.rpow_pos_of_pos he _) hd,hm.trans ?_⟩
  have hh := hy.scale.error_base (hg.target ht).1
  have hr : 0 < S.E₀ e :=
    hy.scale.base.trans_le (S.error_lower hy.scale.base.le)
  exact (mul_le_mul_of_nonneg_left hh hy.toBand.accuracy_pos.le).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))


theorem MassSetup.law (h : S.MassSetup r K L H B) :
    S.Inner fun T => ∀ ω₀, Allowance ω₀ → S.MassLaw T ω₀ := by
  filter_upwards [h.samples,ScaleLimit.pos] with T ht hT
  refine ⟨ht.1,?_⟩
  intro ω₀ hω
  obtain ⟨C,hC,ξ,hξ,hb⟩ := ht.2 ω₀ hω
  obtain ⟨U,V,hu⟩ := h.stage.uniform h.positive hT hω hξ hb
  have hc := h.positive
  refine ⟨h.stage.mass_data hc,h.stage.tails hc _,⟨C,hC,ξ,hξ,?_⟩,
    hu.mono (fun _ hv => hv.accumulation),?_,?_⟩
  · filter_upwards [hb,ScaleLimit.pos,logScale_tendsto.eventually (eventually_ge_atTop 0)]
      with e he hp hl
    refine ⟨he.1,?_⟩
    intro d hd
    have hd' : Wide ω₀ e d := ⟨hd.1,hd.2.trans (le_add_of_nonneg_right (by positivity))⟩
    have hs := he.2 _ hd'
    exact ⟨hs.cone,hs.signs,hs.identity⟩
  · obtain ⟨_,hv⟩ := hu.exists
    exact fun _ hk => hv.regimes hk
  intro hn
  have he : Allowance (enlarged ω₀) := hω.enlarge
  obtain ⟨_,_,_,ha,hb⟩ := ht.2 _ he
  obtain ⟨_,_,hs⟩ := h.stage.uniform hc hT he ha hb
  obtain ⟨_,hs'⟩ := hs.exists
  exact ⟨hs'.critical hn,hs'.curve hω hn⟩

end Shot
end ReturnLaws
