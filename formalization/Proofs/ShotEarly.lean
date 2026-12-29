module

public import Statement
public import Proofs.ShotRoute

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exponential approximation on any early interval of negative action -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

structure Early (S : Shot s) (e d x ξ : ℝ) : Prop where
  gap : S.D.P.S x ≤ -4*ξ
  size : S.scaledM e d x ∈ Icc (Real.exp (-ξ/e)) (Real.exp (ξ/e))

theorem Early.pos (h : S.Early e d x ξ) (he : 0 < e) : 0 < S.M e d x :=
  (scaledM_bound he h.gap h.size).1

theorem Early.small (h : S.Early e d x ξ) (he : 0 < e) :
    S.M e d x ≤ Real.exp (-(3*ξ)/e) := (scaledM_bound he h.gap h.size).2

theorem Early.column (h : S.Early e d x ξ) (hl : 0 < S.dLin e) (hd : 0 < d)
    {v : Vec s} (hv : S.D.P.inverseWeight e x * ‖v-S.reference e d x‖ ≤ Real.exp (-ξ/e)) :
    ‖v‖ ≤ 2*S.M e d x := by
  have hb : ‖v-S.reference e d x‖ ≤ S.M e d x :=
    le_of_mul_le_mul_left (hv.trans h.size.1) (S.D.P.inverse_pos _ _)
  have hh := norm_le_norm_add_norm_sub' v (S.reference e d x)
  rw [reference_norm hl hd] at hh
  linarith only [hh,hb]

theorem Early.controls (h : S.Early e d x ξ) (hl : 0 < S.dLin e) (hd : 0 < d)
    (hw : S.error e d x ≤ Real.exp (-ξ/e)) :
    ‖S.y e d x‖ ≤ 2*S.M e d x ∧ ‖S.variation e d x‖ ≤ 2*S.M e d x := by
  have hp := (S.D.P.inverse_pos e x).le
  exact ⟨h.column hl hd ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (norm_nonneg _)) hp).trans hw),
    h.column hl hd ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (norm_nonneg _)) hp).trans hw)⟩

theorem Early.product (h : S.Early e d x ξ) (he : 0 < e) :
    S.D.P.inverseWeight e x * (S.M e d x)^2 ≤ Real.exp (-(2*ξ)/e) := by
  rw [sq,← mul_assoc]
  apply (mul_le_mul h.size.2 (h.small he) (h.pos he).le (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← add_div,show ξ + -(3*ξ) = -(2*ξ) by ring]

theorem Early.sources (h : S.Early e d x ξ) (hj : S.Journey e R Q A) (hd : 0 < d)
    (hx : x ∈ Icc S.start S.right) (hb : ‖S.y e d x‖ ≤ R)
    (hw : S.error e d x ≤ Real.exp (-ξ/e)) :
    S.D.P.inverseWeight e x * ‖S.source e d x‖ ≤ 4*Q*Real.exp (-(2*ξ)/e) ∧
    S.D.P.inverseWeight e x * ‖S.tangentSource e d x‖ ≤ 4*Q*Real.exp (-(2*ξ)/e) := by
  have hp := S.D.P.inverse_pos e x
  have hm := h.pos hj.pos
  have hv := hj.bound hx
  have hk := hv.positive
  obtain ⟨hy,ht⟩ := h.controls hj.dlin hd hw
  have hh : S.D.P.inverseWeight e x * (Q*(2*S.M e d x)^2) ≤ 4*Q*Real.exp (-(2*ξ)/e) :=
    calc
      _ = 4*Q*(S.D.P.inverseWeight e x * S.M e d x^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.product hj.pos) (by positivity)
  constructor
  · exact (mul_le_mul_of_nonneg_left ((hv.value (by decide) hb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) hk.le)) hp.le).trans hh
  have hs := hv.slope.value (by decide) hb
  rw [pow_one] at hs
  refine le_trans (mul_le_mul_of_nonneg_left
    (((S.D.current x e (S.y e d x)).le_opNorm _).trans (mul_le_mul
      (hs.trans (mul_le_mul_of_nonneg_left hy hk.le)) ht (norm_nonneg _) (by positivity))) hp.le) ?_
  rwa [mul_assoc Q,← sq]


structure Approach (S : Shot s) (e d b R Q A ξ : ℝ) : Prop where
  journey : S.Journey e R Q A
  height : 0 < d
  span : b ∈ Icc S.start S.right
  early : ∀ x ∈ Icc S.start b, S.Early e d x ξ
  radius : 2 * Real.exp (-(3*ξ)/e) < S.δ
  loss : (8*A*Q*(S.right-S.start)) * Real.exp (-ξ/e) < e

namespace Approach
variable {F : S.Model e} (h : S.Approach e d b R Q A ξ)
include h

theorem improve (hx : x ∈ Icc S.start b) (hf : F.Safe d x)
    (hw : ∀ y ∈ Icc S.start x, S.error e d y ≤ Real.exp (-ξ/e)) :
    S.error e d x < Real.exp (-ξ/e) := by
  have hj := h.journey
  have ha := hj.transfer.large
  have he := hj.pos
  have hq := zero_lt_one.trans_le hj.route.bounds.large
  have hy (y) (hy : y ∈ Icc S.start x) := Icc_subset_Icc_right hf.1.2 hy
  have hv := hf.valid.error_estimate hj.stage hf.1 hj.transfer hj.line
    (fun _ hu => (hj.bound (hy _ hu)).diff (hj.safe hf hu))
    (fun _ hu => (h.early _ (Icc_subset_Icc_right hx.2 hu)).sources hj h.height
      (hy _ hu) (hj.safe hf hu) (hw _ hu))
  apply hv.trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hf.1.2 S.start) (by positivity)) (by norm_num))
  rw [show -(2*ξ)/e = -ξ/e + -ξ/e by ring,Real.exp_add]
  have ht := h.loss
  rw [neg_div] at ht
  field_simp
  linarith only [ht]

theorem accurate (hx : x ∈ Icc S.start b) (hf : F.Safe d x) :
    S.error e d x < Real.exp (-ξ/e) := by
  have hj := h.journey
  have hc := hf.valid.cont_error hj.stage hf.1 hj.transfer.lin
  have ha : 0 < Real.exp (-ξ/e) - S.error e d S.start := by
    rw [hj.initial hf.valid,sub_zero]
    exact Real.exp_pos _
  apply sub_pos.mp
  refine strict_of_improve (continuousOn_const.sub hc) ha ?_ x (right_mem_Icc.mpr hx.1)
  intro t ht hw
  have hft : F.Safe d t :=
    ⟨Icc_subset_Icc_right hf.1.2 ht,fun _ hy => hf.2 _ (Icc_subset_Icc_right ht.2 hy)⟩
  exact sub_pos.mpr (h.improve (Icc_subset_Icc_right hx.2 ht) hft
    (fun _ hy => sub_nonneg.mp (hw _ hy)))


theorem path (F : S.Model e) (hx : x ∈ Icc S.start b) : ‖F.path d x‖ < S.δ := by
  have hj := h.journey
  have ha := left_mem_Icc.mpr h.span.1
  have h₀ : ‖F.path d S.start‖ < S.δ := by
    rw [F.init,data_eq hj.line hj.transfer.lin]
    change ‖S.reference e d S.start‖ < _
    rw [reference_norm hj.dlin h.height]
    linarith only [(h.early _ ha).small hj.pos,h.radius,Real.exp_pos (-(3*ξ)/e)]
  by_contra! h₁
  obtain ⟨t,ht,he,hh⟩ := first_equality hx.1 (F.cont d).norm.continuousOn h₀ h₁
  have ht' := Icc_subset_Icc_right hx.2 (Ioc_subset_Icc_self ht)
  have hs : F.Safe d t := by
    refine ⟨Icc_subset_Icc_right h.span.2 ht',?_⟩
    intro u hu
    rcases hu.2.eq_or_lt with rfl|hlt
    · exact he.le
    exact (hh u ⟨hu.1,hlt⟩).le
  have hv := ((h.early _ ht').controls hj.dlin h.height (h.accurate ht' hs).le).1
  rw [hs.valid.eq,he] at hv
  exact (hv.trans (mul_le_mul_of_nonneg_left ((h.early _ ht').small hj.pos)
    (by norm_num))).not_gt h.radius

theorem error_bound (hx : x ∈ Icc S.start b) : S.error e d x < Real.exp (-ξ/e) :=
  h.accurate (F := h.journey.model.some) hx
    ⟨Icc_subset_Icc_right h.span.2 hx,fun _ hy =>
      (h.path _ (Icc_subset_Icc_right hx.2 hy)).le⟩

theorem no_hit (hcoord : t ∈ Icc (-S.T₁) S.T₁) (hb : S.D.X t = b) :
    S.NoHit e d t := by
  apply h.journey.model.some.no_hit h.journey.stage hcoord
  rw [hb]
  exact fun _ => h.path _

end Approach

theorem Route.approach (h : S.Route R Q) (hb : b ∈ Icc S.start S.right) (hn : b < S.D.P.b)
    (hω : Allowance ω₀) : ∃ A > 0, ∃ ξ > 0, Small fun e => ∀ d, Wide ω₀ e d →
      S.Approach e d b R Q A ξ := by
  obtain ⟨A,hA,hj⟩ := h.journeys
  obtain ⟨ξ,hξ,hs⟩ := h.stage.gap (show b ∈ Ico S.start S.D.P.b from ⟨hb.1,hn⟩)
  refine ⟨A,hA,ξ,hξ,?_⟩
  filter_upwards [hj,h.stage.range hω hξ,
    ScaleLimit.linear (show 0 < 3*ξ by positivity) 2,
    ScaleLimit.id_zero.eventually (gt_mem_nhds h.stage.pos),
    ScaleLimit.exponential hξ (8*A*Q*(S.right-S.start)) 1] with e he hm hr hd hl
  intro d hd'
  refine ⟨he,hd'.1,hb,?_,hr.trans_lt hd,by simpa using hl⟩
  intro x hx
  exact ⟨hs x hx,hm d hd' x (h.stage.subset (Icc_subset_Icc_right hb.2 hx))⟩

theorem Route.excludes (h : S.Route R Q) (ht : t ∈ Ico (-S.T₁) 0) (hω : Allowance ω₀) :
    Small fun e => ∀ d, Wide ω₀ e d → S.NoHit e d t := by
  have hz : (0:ℝ) ∈ Icc (-S.T₁) S.T₁ := ⟨neg_nonpos.mpr h.stage.length.le,h.stage.length.le⟩
  have ht' : t ∈ Icc (-S.T₁) S.T₁ := ⟨ht.1,ht.2.le.trans hz.2⟩
  have hn := (h.stage.mono ht' hz ht.2).trans_eq h.stage.coord.2.1
  obtain ⟨_,_,_,_,ha⟩ := h.approach (h.stage.full ht') hn hω
  exact ha.mono fun _ he _ hd => (he _ hd).no_hit ht' rfl

end Shot
end ReturnLaws
