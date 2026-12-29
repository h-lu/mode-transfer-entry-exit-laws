module

public import Statement
public import Proofs.GapPhysical

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Gapped transport on every closed regular interval, including singletons -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
open Arc Lyapunov.Channel
variable {J : P.Arc a b} {H₀ : ℝ}

structure LinearStage (P : Passage n d m) (X : ℝ → ℝ) (δ e M r : ℝ) : Prop where
  data : P.Expansion X δ e M
  step : Threshold M e
  continuation : Plant.Continuation P M r
  regular : ∀ a b, a < b → Icc a b ⊆ P.regularSet →
    ∃ J : P.Arc a b, J.Bounds M ∧ J.V = P.r ∧ J.L = P.l
  row : ∀ t ∈ P.regularSet, ‖P.l t‖ ≤ M ∧ UnitLine (P.A₀ t) (P.lam t) (P.r t) (P.l t)

namespace Plant.Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}

theorem linear_stage (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ r > 0, ∀ᶠ M : ℝ in atTop, Small fun e => ∀ i ∈ K, (D i).LinearStage X δ e M r := by
  obtain ⟨r,hr,hc⟩ := R.extensions
  obtain ⟨L,_,hl⟩ := R.trace_bound
  refine ⟨r,hr,?_⟩
  filter_upwards [expansion hδ hx,hc,R.original_bounds,eventually_ge_atTop L] with M hd ht ho hm
  filter_upwards [hd,threshold M] with e he hp i hi
  refine ⟨he i hi,hp,ht i hi,?_,?_⟩
  · exact fun a b hab hs => ⟨R.original hi hab hs,ho i hi a b hab hs,rfl,rfl⟩
  intro t hs
  have h₀ := (hl i hi _ hs).1
  simp only [trace,Prod.norm_def,max_le_iff] at h₀
  exact ⟨h₀.2.2.trans hm,((R.base.entry _ hi).spectral hs).2⟩

end Plant.Gauge

namespace LinearStage
variable (h : P.LinearStage X δ e M r)
include h

theorem piece (hab : a < b) (hs : Icc a b ⊆ P.regularSet) :
    ∃ J : P.Arc a b, J.Estimate X δ e M ∧ J.V = P.r ∧ J.L = P.l ∧
      J.lead δ = P.regularMap δ b a ∧ J.c δ = P.transport δ := by
  obtain ⟨J,hj,hv,hl⟩ := h.regular a b hab hs
  have hc : J.c δ = P.transport δ := by unfold c transport; rw [hv,hl]
  exact ⟨J,⟨hj,h.data,h.step⟩,hv,hl,by unfold lead Arc.carry regularMap; rw [hc,hv,hl],hc⟩

theorem diagonal (ht : t ∈ P.regularSet) :
    ‖plain P X δ e t t - P.regularMap δ t t‖ ≤ 1+M ∧
    plain P X δ e t t (P.r t) = P.regularMap δ t t (P.r t) := by
  have hl := h.row _ ht
  have hu : plain P X δ e t t = 1 := by
    simp [plain,normEvol,(h.data.flow _ ht.1).1]
  have hv : P.regularMap δ t t = outer (P.r t) (P.l t) := by simp [regularMap]
  rw [hu,hv]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by linarith [h.data.pos]) ?_,?_⟩
  · intro v
    change ‖v - P.l t v • P.r t‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_smul,hl.2.2,mul_one,add_mul,one_mul]
    exact add_le_add le_rfl ((P.l t).le_of_opNorm_le hl.1 v)
  change P.r t = P.l t (P.r t) • P.r t
  rw [hl.2.1.2.2,one_smul]

theorem gaps (h₁ : 1+M ≤ C) (h₂ : endCost M ≤ C) (hξ : ξ ≤ decay (Arc.factor M)) :
    OnPairs P.a P.v fun t x => Icc t x ⊆ P.regularSet →
      ‖plain P X δ e x t - P.regularMap δ x t‖ ≤ C*(e + Real.exp (-ξ*(x-t)/e)) ∧
      ‖plain P X δ e x t (P.r t) - P.regularMap δ x t (P.r t)‖ ≤ C*e := by
  intro t ht x hx hs
  have hm := h.data.pos
  have hc : 0 < C := lt_of_lt_of_le (by positivity) h₁
  have he := h.data.small.1
  rcases hx.1.eq_or_lt with rfl | htx
  · obtain ⟨hg,hl⟩ := h.diagonal (hs (left_mem_Icc.mpr le_rfl))
    simp only [hl,sub_self,norm_zero]
    refine ⟨(hg.trans h₁).trans ?_,by positivity⟩
    simp only [mul_zero,zero_div,Real.exp_zero]
    nlinarith
  obtain ⟨J,hj,hv,_,hp,_⟩ := h.piece htx hs
  rw [← hp,← hv]
  refine ⟨hj.gap.trans (mul_le_mul h₂ (add_le_add le_rfl ?_)
    (add_nonneg he.le (tail_pos _ _ _ _).le) hc.le),
    hj.leading.trans (mul_le_mul_of_nonneg_right h₂ he.le)⟩
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hξ) (sub_nonneg.mpr htx.le)) he.le)

end LinearStage

end Passage
end ReturnLaws
