module

public import Statement
public import Proofs.GapRegular
public import Proofs.CutInput

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two fixed end intervals and the current normalization, with no restriction in between -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
open Arc Lyapunov.Channel
variable {J : P.Arc a b} {H₀ : ℝ}
variable {j : Fin m} {u z : ℝ} {v : Vec n}

theorem Base.cut_extent (h : Base K D γ) (hr : 0 < r) :
    ∃ σ ∈ Ioc 0 r, ∀ i ∈ K, ∀ j, σ ≤ (D i).right j - (D i).left j := by
  rcases K.eq_empty_or_nonempty with hK|⟨z,hz⟩
  · exact ⟨r,⟨hr,le_rfl⟩,by simp [hK]⟩
  have hh : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ j, σ < (D z).right j - (D z).left j :=
    eventually_all.mpr (fun j => (eventually_lt_nhds
      (sub_pos.mpr ((h.entry z hz).cuts j).2.1)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨σ,hσ,hw⟩ := (hh.and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨σ,⟨hw.1,hw.2.le⟩,fun i hi j => ?_⟩
  rw [(h.fixed i hi z hz).1,(h.fixed i hi z hz).2]
  exact (hσ j).le

structure CutStage (P : Passage n d m) (X : ℝ → ℝ) (δ e M r σ η : ℝ) : Prop where
  stage : P.LinearStage X δ e M r
  rate : P.Rate e η
  width : σ ∈ Ioc 0 r
  margin : 4*η = decay (Arc.factor M)*σ
  small : Arc.loss M * e ≤ 1/2
  uniform : OnPairs P.a P.v (fun s t => ‖P.V X δ e t s‖ ≤ Real.exp (η/e))

namespace CutStage
variable (h : P.CutStage X δ e M r σ η)
include h

theorem chain (ha : a ∈ Icc P.a P.v) (hx : x ∈ Icc P.a P.v) (hb : b ∈ Icc P.a P.v)
    (v : Vec n) : P.V X δ e b a v = P.V X δ e b x (P.V X δ e x a v) :=
  congrArg (fun A : Op n => A v)
    (rate_chain h.stage.data.flow h.rate.ordered h.rate.integrable hb hx ha).symm

theorem change (ha : a ∈ Icc P.a P.v) (hb : b ∈ Icc a P.v) :
    ∃ c ∈ Ioc 0 (Real.exp (η/e)), P.V X δ e b a = c • plain P X δ e b a := by
  refine ⟨_,⟨Real.exp_pos _,Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
    h.stage.data.small.1.le)⟩,rate_change _ _ _ _ _ _⟩
  have hh := h.rate.segment ha hb
  rw [abs_sub_comm] at hh
  exact (abs_le.mp hh).2

theorem absorb (hw : b-a = σ) :
    Real.exp (η/e)*Real.exp (η/e)*tail (Arc.factor M) e a b = Real.exp (-(2*η)/e) := by
  unfold tail
  rw [← Real.exp_add,← Real.exp_add,← add_div,← add_div,hw,neg_mul,← h.margin]
  ring_nf

theorem at_left (ha : a ∈ P.regularSet) (hb : b ∈ P.regularSet) (hw : σ ≤ b-a) :
    ∃ J : P.Arc a (a+σ), J.Estimate X δ e M ∧ J.V a = P.r a ∧ J.L a = P.l a := by
  have hw' := h.width
  have hh : a+σ ≤ b := by linarith
  obtain ⟨J,hJ,hv,hl⟩ := h.stage.continuation a ha a (a+σ) (lt_add_of_pos_right _ hw'.1)
    (Icc_subset_Icc ha.1.1 (hh.trans hb.1.2)) (by
      intro y hy
      rw [mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith [hy.1,hy.2,hw'.1,hw'.2])
  exact ⟨J,⟨hJ,h.stage.data,h.stage.step⟩,hv,hl⟩

theorem at_right (ha : a ∈ P.regularSet) (hb : b ∈ P.regularSet) (hw : σ ≤ b-a) :
    ∃ J : P.Arc (b-σ) b, J.Estimate X δ e M ∧ J.V b = P.r b ∧ J.L b = P.l b := by
  have hw' := h.width
  have hh : a ≤ b-σ := by linarith
  obtain ⟨J,hJ,hv,hl⟩ := h.stage.continuation b hb (b-σ) b (sub_lt_self _ hw'.1)
    (Icc_subset_Icc (ha.1.1.trans hh) hb.1.2) (by
      intro y hy
      rw [mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith [hy.1,hy.2,hw'.1,hw'.2])
  exact ⟨J,⟨hJ,h.stage.data,h.stage.step⟩,hv,hl⟩

end CutStage

end Passage
end ReturnLaws
