module

public import Statement
public import Proofs.EntryCost

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The entire frozen entrance assertion and the uniform nonvanishing test -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}


theorem FrozenData.mono {A : ℝ} (h : P.FrozenData δ C) (hc : C ≤ A) :
    P.FrozenData δ A := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,η,hη,h₈⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),
    η,hη,fun t ht => (h₈ _ ht).trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)⟩

theorem FrozenData.nonzero (h : P.FrozenData δ C) (hd : 0 < δ)
    (hδ : C*δ < β) (hb : β ≤ |P.l P.a P.θ|) : P.incident δ ≠ 0 := by
  intro he
  have hh := h.2.2.2.2.2.2.1
  rw [he,zero_sub,abs_neg,abs_mul,abs_of_pos hd,pow_two,← mul_assoc] at hh
  rw [mul_comm δ] at hh
  exact hδ.not_ge (hb.trans (le_of_mul_le_mul_right hh hd))

namespace Plant.Gauge.Walk
variable {R : Plant K D γ ρ} {H : R.Gauge} (F : H.Walk X)

include F in
theorem frozen_data (hx : X 0 = 0) :
    ∃ C > 0, Small fun δ => ∀ i ∈ K, (D i).FrozenData δ C := by
  obtain ⟨L,_,M,_,hm⟩ := H.modes
  obtain ⟨u,hu,_,hen⟩ := F.enters hx
  obtain ⟨C,hC,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (Layer.errorSize H.gap L H.quadratic)).and
      (eventually_ge_atTop (Layer.tailSize H.gap L M H.quadratic)))).exists
  refine ⟨C,hC,?_⟩
  filter_upwards [H.tiny,Ioo_mem_nhdsGT hu] with δ hδ hd i hi
  have hh := F.frozen_eq hi hδ hx
  obtain ⟨he,hs⟩ := hen i hi δ hδ hd.2.le 0 (by simpa using hu.le)
  obtain ⟨hg,hk⟩ := F.frozen_integrable hi hδ hx
  obtain ⟨ht,hq,hb⟩ := F.incident hi hδ hx (hm i hi)
  refine ⟨(F.selected hi hδ (left_mem_Icc.mpr H.radius.le) (frozen_stop hx)).1,
    enters_congr zero_lt_one he (hh.mono Icc_subset_Ici_self),
    fun t h => by rw [hh h.le]; exact hs t h,ht,hg,hk,
    hq.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)),
    H.gap,H.gap_pos,fun t h => (hb t h).trans
      (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)⟩

end Plant.Gauge.Walk

theorem Base.frozen_data (h : Base K D γ) :
    ∃ C > 0, Small fun δ => ∀ i ∈ K, (D i).FrozenData δ C := by
  obtain ⟨_,⟨R⟩⟩ := h.plant
  obtain ⟨H⟩ := R.gauge
  let hx := Stop.make H.radius
  obtain ⟨F⟩ := H.walk hx
  exact F.frozen_data ((Stop.pos_arg _ le_rfl).trans hx.zero)

theorem Base.incident_nonzero (h : Base K D γ) :
    ∀ β > 0, Small fun δ => ∀ i ∈ K, let P := D i
      β ≤ |P.l P.a P.θ| → P.incident δ ≠ 0 := by
  intro β hb
  obtain ⟨C,_,hC⟩ := h.frozen_data
  filter_upwards [hC,ScaleLimit.pos,ScaleLimit.mul_small C hb] with δ hd hδ hh i hi
  exact (hd i hi).nonzero hδ hh

end Passage
end ReturnLaws
