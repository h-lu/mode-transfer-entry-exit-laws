module

public import Statement
public import Proofs.AiryMember

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Continuity of both turns from strict sign information -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Member
variable (i : Member a b 𝒦)

theorem inside (hx : x ∈ Icc a b) (hy : i.Q x < 0) : x ∈ Ioo i.l i.r := by
  refine ⟨lt_of_not_ge (fun h => ?_),lt_of_not_ge (fun h => ?_)⟩
  · rcases h.eq_or_lt with rfl|hl
    · exact hy.ne i.zero_l
    exact (i.positive (.inl ⟨hx.1,hl⟩)).not_ge hy.le
  rcases h.eq_or_lt with he|hl
  · rw [← he,i.zero_r] at hy
    exact lt_irrefl _ hy
  exact (i.positive (.inr ⟨hl,hx.2⟩)).not_ge hy.le

theorem before (hq : x < i.r) (hp : 0 < i.Q x) : x < i.l := by
  rcases lt_trichotomy x i.l with h|h|h
  · exact h
  · rw [h,i.zero_l] at hp
    exact (lt_irrefl _ hp).elim
  exact ((i.negative ⟨h,hq⟩).not_ge hp.le).elim

theorem after (hq : i.l < x) (hp : 0 < i.Q x) : i.r < x := by
  rcases lt_trichotomy i.r x with h|h|h
  · exact h
  · rw [← h,i.zero_r] at hp
    exact (lt_irrefl _ hp).elim
  exact ((i.negative ⟨hq,h⟩).not_ge hp.le).elim

theorem interior (hx : x ∈ Ioo i.l i.r) : x ∈ Icc a b :=
  ⟨(i.left.trans hx.1).le,(hx.2.trans i.right).le⟩

def mid := (i.l+i.r)/2
theorem mid_between : i.mid ∈ Ioo i.l i.r := by
  unfold mid
  constructor <;> linarith only [i.gap]

theorem stays_inside (hx : x ∈ Ioo i.l i.r) :
    ∀ᶠ j in 𝓝 i, x ∈ Ioo j.l j.r := by
  have hm := i.interior hx
  filter_upwards [(point hm).continuousAt.eventually (gt_mem_nhds (i.negative hx))]
    with j hj
  exact j.inside hm hj

theorem left_cont : Continuous (Member.l (a := a) (b := b) (𝒦 := 𝒦)) := by
  refine continuous_iff_continuousAt.mpr fun i => tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,hu⟩ := exists_between (max_lt i.left hx)
    have h₁ := (max_lt_iff.mp ht).1
    have hm : t ∈ Icc a b := ⟨h₁.le,(hu.trans (i.gap.trans i.right)).le⟩
    have hp := i.positive (x := t) (.inl ⟨h₁.le,hu⟩)
    filter_upwards [i.stays_inside i.mid_between,(point hm).continuousAt.eventually
      (lt_mem_nhds hp)] with j hj hv
    exact (max_lt_iff.mp ht).2.trans (j.before (hu.trans (i.mid_between.1.trans hj.2)) hv)
  intro x hx
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min i.gap hx)
  filter_upwards [i.stays_inside ⟨ht,(lt_min_iff.mp hu).1⟩] with j hj
  exact hj.1.trans (lt_min_iff.mp hu).2

theorem right_cont : Continuous (Member.r (a := a) (b := b) (𝒦 := 𝒦)) := by
  refine continuous_iff_continuousAt.mpr fun i => tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,hu⟩ := exists_between (max_lt i.gap hx)
    filter_upwards [i.stays_inside ⟨(max_lt_iff.mp ht).1,hu⟩] with j hj
    exact (max_lt_iff.mp ht).2.trans hj.2
  intro x hx
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min i.right hx)
  have h₁ := (lt_min_iff.mp hu).1
  have hm : t ∈ Icc a b := ⟨(i.left.trans (i.gap.trans ht)).le,h₁.le⟩
  have hp := i.positive (x := t) (.inr ⟨ht,h₁.le⟩)
  filter_upwards [i.stays_inside i.mid_between,(point hm).continuousAt.eventually
    (lt_mem_nhds hp)] with j hj hv
  exact (j.after (hj.1.trans (i.mid_between.2.trans ht)) hv).trans (lt_min_iff.mp hu).2

theorem mid_cont : Continuous (mid (a := a) (b := b) (𝒦 := 𝒦)) :=
  (left_cont.add right_cont).div_const _

end Member

end Airy
end ReturnLaws
