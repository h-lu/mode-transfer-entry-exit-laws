module

public import Statement
public import Proofs.MassBeyond

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Return and exclusion with a fixed positive margin -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}
variable {κ : ℝ}

structure Prepared (S : Shot s) (T e d C ξ K L B : ℝ) : Prop extends S.Band T e d C ξ K L B where
  accurate : S.accuracy C K L B * S.E e d < 1/2
  far : S.edge*e < 1/2
  limited : S.cost K L B * S.length e d^(S.D.n-1) < S.factor

namespace Prepared
variable (h : S.Prepared T e d C ξ K L B)
include h

theorem early (ht : S.Hit e d t) : -(B*S.length e d) < t := by
  by_contra! he
  have ha := h.toBand.hit_mass ht (.inr (he.trans (neg_le_self h.toBand.width.le)))
  have hm := (h.sample.mono.monotone he).trans
    (h.scale.mass_edge h.sample.height h.sample.feedback h.cut)
  linarith only [hm,h.far,(abs_le.mp ha).1,h.accurate]

theorem before (hu : S.StopAt e d u) (hr : Odd S.D.n ∨
    (Even S.D.n ∧ 1 + S.tolerance C K L B*S.E e d + S.edge*e < S.G e d*S.Jinf)) :
    u < B*S.length e d := by
  by_contra! ht
  rcases hr with hn|⟨hn,hh⟩
  · have hv := h.scale.odd_rate h.sample.height h.sample.feedback h.cut hn
    exact h.limited.not_ge (hv.trans (h.toBand.rate_inner hu ht (abs_of_pos h.toBand.width).le))
  have hm := h.toBand.late_bound hu ht
  have hh' := h.scale.mass_rest h.sample.height h.sample.feedback h.cut hn
  linarith only [hm,hh',hh]

theorem close_hit (hr : Odd S.D.n ∨
    (Even S.D.n ∧ 1 + S.tolerance C K L B*S.E e d + S.edge*e < S.G e d*S.Jinf)) :
    ∃ t ∈ Ioc (-T) T, S.Hit e d t ∧ |t| ≤ B*S.length e d := by
  obtain ⟨u,hu⟩ := h.sample.cone.2.1
  have ht := h.before hu hr
  have hh : S.Hit e d u := hu.resolve_right (fun he => by linarith only [he.1,ht,h.toBand.within])
  have he := h.early hh
  exact ⟨u,⟨(neg_lt_neg h.short).trans he,ht.le.trans h.short.le⟩,hh,
    abs_le.mpr ⟨he.le,ht.le⟩⟩

theorem by_or_clear (ht : t ∈ Icc (-T) T) :
    S.By t e d ∨ S.NoHit e d t :=
  h.sample.model.some.by_or_clear h.sample.stage h.sample.cone.1.1
    (Icc_subset_Icc (neg_le_neg h.toBand.span.le) h.toBand.span.le ht)

theorem under (hn : Even S.D.n) (hl : S.G e d*S.Jinf ≤ 1 - S.accuracy C K L B*S.E e d) :
    S.NoHit e d T := by
  have hs := h.sample.length
  refine (h.by_or_clear (right_mem_Icc.mpr (neg_le_self hs.le))).resolve_left ?_
  rintro ⟨t,_,ht⟩
  have hm : S.mass e d t < S.G e d*S.Jinf :=
    mul_lt_mul_of_pos_left (h.sample.stage.J_lt hn _) h.sample.parameter
  linarith only [hm,hl,(abs_le.mp (h.toBand.hit_mass ht (.inl hn))).1]

theorem regimes (hk : 0 < κ)
    (hs : S.tolerance C K L B*S.E e d + S.edge*e < κ)
    (hr : Odd S.D.n ∨ Even S.D.n ∧ 1+κ ≤ S.G e d*S.Jinf) :
    S.G e d*S.J (S.root e d) = 1 ∧
    ∃ t ∈ Ioc (-T) T, S.Hit e d t ∧ |t| ≤ B*S.length e d ∧
      |S.mass e d t-1| ≤ S.accuracy C K L B*S.E e d := by
  have he : Odd S.D.n ∨ 1 < S.G e d*S.Jinf := hr.imp_right fun hh => by
    linarith only [hk,hh.2]
  obtain ⟨t,ht,ha,hb⟩ := h.close_hit (hr.imp_right fun hh =>
    ⟨hh.1,by linarith only [hs,hh.2]⟩)
  exact ⟨h.sample.stage.solve h.sample.parameter he,t,ht,ha,hb,
    h.toBand.hit_mass ha (.inr (abs_le.mp hb).2)⟩

theorem root_estimate (hk : 0 < κ)
    (hs : S.tolerance C K L B*S.E e d + S.edge*e < κ)
    (hr : Odd S.D.n ∨ Even S.D.n ∧ 1+κ ≤ S.G e d*S.Jinf)
    (hinv : ∀ M > 0, (Odd S.D.n ∨ (Even S.D.n ∧ 1+κ ≤ M*S.Jinf)) →
      ∀ x y r, M*S.J y = 1 → |M*S.J x - 1| ≤ r → r ≤ ρ →
        |x-y| ≤ H*r/S.logWeight y)
    (hρ : S.accuracy C K L B*S.E e d ≤ ρ)
    (hb : B ≤ A) (ha : S.accuracy C K L B ≤ A) (hd : H*S.accuracy C K L B ≤ A) :
    S.MassRoot T e d A := by
  obtain ⟨he,t,ht,hh,hw,hm⟩ := h.regimes hk hs hr
  have hi := hinv _ h.sample.parameter hr _ _ _ he hm hρ
  refine ⟨he,fun _ => h.sample.stage.root_unique h.sample.parameter he,t,ht,hh,
    hw.trans (mul_le_mul_of_nonneg_right hb h.scale.pos.le),
    hm.trans (mul_le_mul_of_nonneg_right ha h.scale.E_pos.le),hi.trans ?_⟩
  rw [← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd h.scale.E_pos.le)
    (S.logWeight_pos _).le

end Prepared

structure IntervalLaw (S : Shot s) (T : ℝ) (ω₀ : ℝ → ℝ) (C ξ K L B : ℝ) : Prop where
  stage : S.Stage
  feedback : 0 < S.D.c
  allowance : Allowance ω₀
  length : 0 < T
  cut : S.Cut B
  uniform : ∀ᶠ z in heights ω₀, S.Prepared T z.1 z.2 C ξ K L B

theorem Stage.uniform (h : S.Stage) (hc : 0 < S.D.c) (hT : 0 < T)
    (hω : Allowance ω₀) (hξ : 0 < ξ)
    (hh : Small fun e => S.Ray e C ∧ ∀ d, Wide ω₀ e d → S.Sample T e d C ξ) :
    ∃ K L, ∀ᶠ B in atTop, S.IntervalLaw T ω₀ C ξ K L B := by
  obtain ⟨K,_,hk⟩ := h.charts
  obtain ⟨L,hL,hl⟩ := h.rate_bound
  refine ⟨K,L,?_⟩
  filter_upwards [h.cuts] with B hb
  refine ⟨h,hc,hω,hT,hb,?_⟩
  have hf := heights_fst ω₀
  have he := ScaleLimit.id_zero.comp hf
  have hw := (h.length_tendsto hω).mono_right nhdsWithin_le_nhds
  have hv := (hw.pow (S.D.n-1)).const_mul (S.cost K L B)
  rw [zero_pow h.prev.ne',mul_zero] at hv
  filter_upwards [hf.eventually hk,hf.eventually hh,heights_wide ω₀,
    hf.eventually (ScaleLimit.linear hξ C),h.scales hω,
    (hw.const_mul B).eventually_lt_const (by rwa [mul_zero] : B*0 < T),
    ((h.E_tendsto hω).const_mul (S.accuracy C K L B)).eventually_lt_const
      (by norm_num : S.accuracy C K L B*0 < 1/2),
    (he.const_mul S.edge).eventually_lt_const (by norm_num : S.edge*0 < 1/2),
    hv.eventually_lt_const (h.factor_pos hc)] with z hz hs hd hi hp ht ha hr hu
  have hy := hs.2 _ hd
  exact ⟨⟨⟨hy,hz,hp⟩,hb,hL,hl,hy.init.trans hi,ht⟩,ha,hr,hu⟩

namespace IntervalLaw
variable (h : S.IntervalLaw T ω₀ C ξ K L B)
include h

theorem accumulation : ∃ A > 0, Small fun e =>
    ∀ d, RangeD ω₀ e d → S.Accumulation e d B A := by
  refine ⟨max 1 (S.tolerance C K L B),one_pos.trans_le (le_max_left _ _),heights_iff.mp ?_⟩
  filter_upwards [h.uniform] with z hz
  have hh := hz.toBand.accumulation
  exact ⟨hh.1,fun t ht hy => (hh.2 _ ht hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.scale.E_pos.le)⟩

theorem regimes (hk : 0 < κ) : ∃ A > 0, Small fun e => ∀ d, RangeD ω₀ e d →
    (Odd S.D.n ∨ (Even S.D.n ∧ 1+κ ≤ S.G e d*S.Jinf) → S.MassRoot T e d A) ∧
    (Even S.D.n → S.G e d*S.Jinf ≤ 1-κ → S.NoHit e d T) := by
  obtain ⟨H,_,ρ,hρ,hinv⟩ := h.stage.invert_mass hk
  let U := S.accuracy C K L B
  let A := max B (max U (H*U))
  have hB : B ≤ A := le_max_left _ _
  have hA : U ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hH : H*U ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have he := h.stage.E_tendsto h.allowance
  have hm := (he.const_mul (S.tolerance C K L B)).add
    ((ScaleLimit.id_zero.comp (heights_fst ω₀)).const_mul S.edge)
  rw [mul_zero,mul_zero,add_zero] at hm
  have hu := he.const_mul U
  rw [mul_zero] at hu
  refine ⟨A,h.cut.pos.trans_le hB,heights_iff.mp ?_⟩
  filter_upwards [h.uniform,hm.eventually_lt_const hk,hu.eventually_lt_const hρ,
    hu.eventually_lt_const hk] with z hz hs hr he'
  refine ⟨fun hh => hz.root_estimate hk hs hh hinv hr.le hB hA hH,fun hn hl => hz.under hn ?_⟩
  exact hl.trans (sub_le_sub_left he'.le 1)

end IntervalLaw
end Shot
end ReturnLaws
