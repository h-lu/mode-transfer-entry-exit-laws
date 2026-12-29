module

public import Statement
public import Proofs.Exponential
public import Proofs.TripleTransition

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Parameter choices on the logarithmic scale -/

theorem choose_small {α : Type} [Nonempty α] {p : ℝ → α → Prop}
    (h : Small fun e => ∃ a, p e a) :
    ∃ a : ℝ → α, Small fun e => p e (a e) :=
  ⟨fun e => Classical.epsilon (p e),h.mono (fun _ ha => Classical.epsilon_spec ha)⟩

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}
open Gaussian

def tune (q e : ℝ) := Real.sqrt (e * (logScale e / 2 + q))

theorem tune_base (t : ℝ) : Tendsto (fun e => logScale e / 2 + t) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [logScale_tendsto.eventually (eventually_ge_atTop (2*(b-t)))] with e he
  linarith

theorem tune_zero (t : ℝ) : Tendsto (tune t) (𝓝[>] 0) (𝓝 0) := by
  have h := ((ScaleLimit.log_small.neg.div_const 2).add (ScaleLimit.id_zero.mul_const t)).sqrt
  simp only [neg_zero,zero_div,zero_mul,add_zero,Real.sqrt_zero] at h
  apply h.congr
  intro e
  unfold tune
  rw [logScale_eq]
  congr 1
  ring

theorem tuning (t : ℝ) : Tuning (tune t) := by
  refine ⟨tune_zero t,?_⟩
  filter_upwards [(tune_zero t).eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    (tune_base t).eventually (eventually_gt_atTop 0),ScaleLimit.pos] with e h ht he
  exact ⟨Real.sqrt_pos.mpr (mul_pos he ht),h.le⟩

theorem z_tune (t : ℝ) (he : 0 < e) :
    z e (tune t e) = Real.sqrt (logScale e / 2 + t) := by
  rw [z,tune,Real.sqrt_mul he.le,mul_comm,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr he).ne']

theorem q_tune (t : ℝ) : Small fun e => q e (tune t e) = t := by
  filter_upwards [ScaleLimit.pos,(tune_base t).eventually (eventually_ge_atTop 0)] with e he ht
  rw [q,z_tune t he,Real.sq_sqrt ht,add_sub_cancel_left]

theorem z_large (t : ℝ) : Tendsto (fun e => z e (tune t e)) (𝓝[>] 0) atTop :=
  (Real.tendsto_sqrt_atTop.comp (tune_base t)).congr'
    (ScaleLimit.pos.mono (fun _ he => (z_tune t he).symm))

theorem q_mono (he : 0 < e) {d f : ℝ} (hd : 0 ≤ d) (hf : d ≤ f) :
    q e d ≤ q e f := by
  unfold q z
  gcongr

theorem tune_mono (he : 0 < e) {l m : ℝ} (hl : l ≤ m) :
    tune l e ≤ tune m e := by
  unfold tune
  gcongr

theorem d_small {d : ℝ} (h : d ∈ Ioc (0:ℝ) (1/4)) : |d| ≤ 1/4 :=
  (abs_of_pos h.1).trans_le h.2

def main (B : Op 3) (t : ℝ) :=
  Real.sqrt Real.pi * mat B 2 0 * Real.exp (-t) + 2 * Real.pi * P B

theorem coarse_limit (B : Op 3) (t : ℝ) :
    Tendsto (fun e => coarse B e (tune t e)/e) (𝓝[>] 0) (𝓝 (main B t)) := by
  have hc : Tendsto (fun e => cdf (Real.sqrt 2 * z e (tune t e))) (𝓝[>] 0) (𝓝 1) :=
    cdf_lim.comp ((z_large t).const_mul_atTop (by positivity))
  have h := (hc.const_mul (2*Real.pi*P B)).const_add
    (Real.sqrt Real.pi * mat B 2 0 * Real.exp (-t))
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [ScaleLimit.pos,(tuning t).2,q_tune t] with e he hd hq
  obtain ⟨h₀,h₁⟩ := pos_terms B he hd.1.le
  rw [coarse,h₀,h₁,hq,← mul_add,mul_div_cancel_left₀ _ he.ne']

theorem D_limit (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64) (t : ℝ) :
    Tendsto (fun e => D B v e (tune t e)/e) (𝓝[>] 0) (𝓝 (main B t)) := by
  obtain ⟨C,_,hs⟩ := coarse_expansion hB hv hv'
  have hh : Tendsto (fun e => C * (Real.sqrt e * logScale e)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [root_scale,mul_zero] using (length_log_small 1).const_mul C
  have ht : Tendsto (fun e => D B v e (tune t e)/e - coarse B e (tune t e)/e)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hh
    filter_upwards [ScaleLimit.pos,(tuning t).2,hs] with e he hd h
    rw [sub_zero,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos he,div_le_iff₀ he]
    apply (h _ (d_small hd)).2.2.trans_eq
    linear_combination C * Real.sqrt e * logScale e * Real.sq_sqrt he.le
  simpa only [sub_add_cancel,zero_add] using ht.add (coarse_limit B t)

theorem P_nonzero (h : mat B 2 0 * P B < 0) : P B ≠ 0 :=
  right_ne_zero_of_mul h.ne

theorem q₀_identity (h : mat B 2 0 * P B < 0) :
    Real.sqrt Real.pi * mat B 2 0 = -(2*Real.pi*P B) * Real.exp (q₀ B) := by
  have hn : mat B 2 0 / (2*Real.sqrt Real.pi*P B) < 0 := by
    rw [div_neg_iff]
    rcases mul_neg_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inl ⟨ha,mul_neg_of_pos_of_neg (by positivity) hb⟩
    · exact Or.inr ⟨ha,by positivity⟩
  rw [q₀,Real.exp_log (abs_pos.mpr hn.ne),abs_of_neg hn]
  have := P_nonzero h
  field_simp
  linear_combination mat B 2 0 * Real.sq_sqrt Real.pi_pos.le

theorem main_eq (h : mat B 2 0 * P B < 0) (t : ℝ) :
    main B t = 2*Real.pi*P B * (1-Real.exp (q₀ B - t)) := by
  rw [main,q₀_identity h,sub_eq_add_neg (q₀ B),Real.exp_add]
  ring

theorem main_pos_ratio (h : mat B 2 0 * P B < 0) (ht : q₀ B < t) :
    main B t ≠ 0 := by
  rw [main_eq h]
  have h' : 0 < 1-Real.exp (q₀ B - t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr ht))
  exact mul_ne_zero (mul_ne_zero (by positivity) (P_nonzero h)) h'.ne'

theorem main_change (h : mat B 2 0 * P B < 0) {l m : ℝ}
    (hl : l < q₀ B) (hm : q₀ B < m) :
    main B l * main B m < 0 := by
  rw [main_eq h,main_eq h,mul_mul_mul_comm,← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero
    (mul_ne_zero (by positivity) (P_nonzero h))) (mul_neg_of_neg_of_pos
      (sub_neg.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hl)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hm))))

theorem D_change (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (h : mat B 2 0 * P B < 0) {l m : ℝ} (hl : l < q₀ B) (hm : q₀ B < m) :
    Small fun e => D B v e (tune l e) * D B v e (tune m e) < 0 := by
  have ht := (D_limit hB hv hv' l).mul (D_limit hB hv hv' m)
  filter_upwards [ht.eventually_lt_const (main_change h hl hm),ScaleLimit.pos] with e hh he
  rwa [div_mul_div_comm,div_lt_iff₀ (mul_pos he he),zero_mul] at hh

theorem D_power (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (h : mat B 2 0 * P B < 0) (ht : q₀ B < t) :
    Small fun e => e^(2:ℝ) ≤ |D B v e (tune t e)| := by
  have hp := abs_pos.mpr (main_pos_ratio h ht)
  have hh := ScaleLimit.id_zero.eventually_lt (D_limit hB hv hv' t).abs hp
  filter_upwards [hh,ScaleLimit.pos] with e he' he
  rw [abs_div,abs_of_pos he,lt_div_iff₀ he] at he'
  rw [Real.rpow_two,sq]
  exact he'.le

theorem bracket {l m : ℝ} (hlm : l ≤ m) :
    Small fun e => tune l e ≤ tune m e ∧
      ∀ d ∈ Icc (tune l e) (tune m e), d ∈ Ioc (0:ℝ) (1/4) ∧ q e d ∈ Icc l m := by
  filter_upwards [(tuning l).2,(tuning m).2,q_tune l,q_tune m,ScaleLimit.pos]
    with e ha hb h₁ h₂ he
  refine ⟨tune_mono he hlm,fun d hd => ?_⟩
  have hh := ha.1.trans_le hd.1
  exact ⟨⟨hh,hd.2.trans hb.2⟩,h₁.symm.trans_le (q_mono he ha.1.le hd.1),
    (q_mono he hh.le hd.2).trans_eq h₂⟩

theorem exists_zero (hB : Coupled B) (hv : b 0 < v) (hv' : v ≤ 0.64)
    (h : mat B 2 0 * P B < 0) {l m : ℝ} (hl : l < q₀ B) (hm : q₀ B < m) :
    Small fun e => ∃ d ∈ Icc (tune l e) (tune m e), Zero B v e l m d := by
  filter_upwards [D_change hB hv hv' h hl hm,bracket (hl.trans hm).le] with e hc hb
  have hcont := (continuous_D B e hv).mono (show Icc (tune l e) (tune m e) ⊆ offsets from
    fun d hd => mem_offsets.mpr (d_small (hb.2 d hd).1))
  have hh : 0 ∈ D B v e '' Icc (tune l e) (tune m e) := by
    rcases mul_neg_iff.mp hc with ⟨ha,ha'⟩|⟨ha,ha'⟩
    · exact intermediate_value_Icc' hb.1 hcont ⟨ha'.le,ha.le⟩
    · exact intermediate_value_Icc hb.1 hcont ⟨ha.le,ha'.le⟩
  obtain ⟨d,hd,hz⟩ := hh
  exact ⟨d,hd,(hb.2 d hd).1,(hb.2 d hd).2,hz⟩

theorem tuning_between {l m : ℝ} (hlm : l ≤ m) {f : ℝ → ℝ}
    (hf : Small fun e => f e ∈ Icc (tune l e) (tune m e)) : Tuning f := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (tune_zero l) (tune_zero m)
    (hf.mono fun _ h => h.1) (hf.mono fun _ h => h.2),?_⟩
  filter_upwards [hf,bracket hlm] with e he hb
  exact (hb.2 _ he).1

end Triple
end ReturnLaws
