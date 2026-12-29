module

public import Statement
public import Proofs.CutFilters

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## LinearData for arbitrary cut interiors and admissible L¹ changes of rate -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
open Arc Lyapunov.Channel
variable {J : P.Arc a b} {H₀ : ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}

namespace CutStage

theorem conclusions (h : P.CutStage X δ e M r σ η) (hp : P.EntrySide γ)
    (hw : ∀ j, σ ≤ P.right j - P.left j) (hc : 1+M ≤ C)
    (hg : endCost M ≤ C) (ht : price M ≤ C) (hd : ξ ≤ decay (Arc.factor M))
    (hξ : ξ ≤ 2*η) : P.LinearData X δ e C ξ ∧ P.Normalized X δ e := by
  have ha := h.stage.data
  have he := ha.small.1
  have hm : M ≤ C := by linarith
  have hc' := ha.pos.le.trans hm
  have hs := mul_le_mul_of_nonneg_right hm (sq_nonneg e)
  refine ⟨⟨ha.flow,ha.shift.trans hs,?_,h.stage.gaps hc hg hd,?_⟩,h.rate.normalized ha.flow⟩
  · exact fun x hx => ⟨((ha.second _ hx).1.trans hs),((ha.second _ hx).2.trans hs)⟩
  intro j
  have hu : Real.exp (-(2*η)/e) ≤ Real.exp (-ξ/e) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hξ) he.le)
  exact (h.transfer (hp.left j) (hp.right j) (hw j)).trans
    (mul_le_mul ht (add_le_add le_rfl hu) (by positivity) hc')

end CutStage

namespace Plant.Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}

theorem cut_stage (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ r > 0, ∃ σ ∈ Ioc 0 r, (∀ i ∈ K, ∀ j, σ ≤ (D i).right j - (D i).left j) ∧
    ∀ᶠ M : ℝ in atTop, ∃ η > 0, Small fun e => ∀ i ∈ K, (D i).CutStage X δ e M r σ η := by
  obtain ⟨r,hr,hr'⟩ := linear_stage hδ hx
  obtain ⟨σ,hσ,hs⟩ := R.base.cut_extent hr
  obtain ⟨F⟩ := H.walk hx
  refine ⟨r,hr,σ,hσ,hs,?_⟩
  filter_upwards [hr',eventually_gt_atTop 0] with M hM hm
  let η := decay (Arc.factor M)*σ/4
  have hη : 0 < η := div_pos (mul_pos (decay_pos (factor_pos hm)) hσ.1) (by norm_num)
  refine ⟨η,hη,?_⟩
  filter_upwards [hM,R.base.norms hη,F.subexp hδ hx hη,
    ScaleLimit.mul_small (Arc.loss M) (by norm_num : (0:ℝ) < 1/2)] with e he ht hu hl i hi
  exact ⟨he i hi,ht i hi,hσ,by unfold η; ring,hl.le,(hu i hi).2.2⟩

theorem linear_data (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∀ᶠ C : ℝ in atTop, Small fun ξ => Small fun e => ∀ i ∈ K,
      (D i).LinearData X δ e C ξ ∧ (D i).Normalized X δ e := by
  obtain ⟨r,_,σ,_,hw,hh⟩ := cut_stage hδ hx
  obtain ⟨M,⟨η,hη,hb⟩,hm⟩ := (hh.and (eventually_gt_atTop (0:ℝ))).exists
  filter_upwards [eventually_ge_atTop (1+M),eventually_ge_atTop (endCost M),
    eventually_ge_atTop (CutStage.price M)] with C hc hg ht
  filter_upwards [Ioo_mem_nhdsGT (decay_pos (factor_pos hm)),
    Ioo_mem_nhdsGT (mul_pos two_pos hη)] with ξ hd hξ
  filter_upwards [hb] with e he i hi
  exact (he i hi).conclusions (R.base.entry i hi) (hw i hi) hc hg ht hd.2.le hξ.2.le

end Plant.Gauge

end Passage
end ReturnLaws
