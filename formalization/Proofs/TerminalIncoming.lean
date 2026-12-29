module

public import Statement
public import Proofs.MiddleThrough
public import Proofs.TerminalGuard

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform subexponential bounds on the actual incoming data at the terminal section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

theorem Middle.fine {f : ℝ → Vec n} {B : ℝ}
    (h : P.Middle X δ e a b C M B η W Y f)
    (hv : OnPairs P.a P.v (fun s t => ‖P.V X δ e t s‖ ≤ Real.exp ((χ/2)/e)))
    (hχ : 0 < χ) (hz : (B+1)*slack (χ/2) e ≤ 1) (ht : t ∈ Icc a b) :
    ‖weighted e (P.action e) Y t‖ ≤ Real.exp (χ/e) := by
  have hu := hv a (h.domain (left_mem_Icc.mpr (ht.1.trans ht.2))) t ⟨ht.1,(h.domain ht).2⟩
  have hd := (ContinuousLinearMap.le_of_opNorm_le _ hu _).trans
    (mul_le_mul_of_nonneg_left h.weighted_start (Real.exp_pos _).le)
  have ha := h.approximate ht (h.moderate ht)
  have hc := slack_pos η e
  have he := h.steps.small
  have hh : 1 ≤ Real.exp ((χ/2)/e) := Real.one_le_exp_iff.mpr (by positivity)
  have hk : slack η e ^ 2 ≤ 1 := pow_le_one₀ hc.le h.steps.unit
  have hb : B+1 ≤ Real.exp ((χ/2)/e) := by
    rw [← slack_inv,← one_div,le_div_iff₀ (slack_pos ..)]
    exact hz
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add (ha.trans (hk.trans hh)) hd).trans
  rw [show Real.exp (χ/e) = Real.exp ((χ/2)/e)*Real.exp ((χ/2)/e) by
    rw [← Real.exp_add]; congr 1; ring]
  linarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos ((χ/2)/e)).le]

namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)


include Z in
theorem u_subexp (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (hχ : 0 < χ) :
    Small fun e => ∀ i ∈ K, let P := D i
      ‖weighted e (P.action e) (P.incoming δ e).y P.u‖ ≤ Real.exp (χ/e) := by
  rcases K.eq_empty_or_nonempty with h|⟨z,hz⟩
  · exact Eventually.of_forall (by simp [h])
  obtain ⟨l,hs⟩ := R.base.short hx
  obtain ⟨C,_,M,_,B,_,η,_,hf⟩ := F.middle Z hr hx hδ (hs _ hz).pos hs
  filter_upwards [F.selected_incoming Z hr hx hδ hd,hf,F.subexp hδ (hr.stop hx) (half_pos hχ),
    slack_small (half_pos hχ) (B+1) one_pos] with e h₁ h₂ h₃ h₄ i hi
  have ha := R.base.entry i hi
  have hh := (h₂ i hi).fine (h₃ i hi).2.2 hχ h₄.le (right_mem_Icc.mpr (hs _ hi).section_lt.le)
  dsimp only
  rw [weighted,(h₁ i hi).2.2.2.2.2 (right_mem_Icc.mpr ha.au.le)]
  exact hh

include Z in
theorem u_slow (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K, let P := D i
      ‖(P.incoming δ e).w P.u - P.star X δ e‖ + ‖(P.incoming δ e).y P.u‖ ≤ C*slack ξ e := by
  obtain ⟨l,hs⟩ := R.base.short hx
  obtain ⟨C,hC,ξ,hξ,h⟩ := F.through Z hr hx hδ hd hs
  refine ⟨C,hC,ξ,hξ,?_⟩
  filter_upwards [h] with e he i hi
  have hh := (he i hi).2.2 _ (right_mem_Icc.mpr (hs i hi).section_lt.le)
  exact le_trans (add_le_add (le_add_of_nonneg_left (norm_nonneg _)) le_rfl) hh

include Z in
theorem u_near (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) :
    Small fun e => ∀ i ∈ K, let P := D i
      ‖(P.incoming δ e).w P.u - P.w₀‖ ≤ 2*e := by
  obtain ⟨C,_,ξ,hξ,h⟩ := F.u_slow Z hr hx hδ hd
  filter_upwards [h,ScaleLimit.linear hξ C,Ioo_mem_nhdsGT H.radius] with e he hb hp i hi
  have hh := F.displaced hi hδ (hr.stop hx) (Ioo_subset_Icc_self hp)
  have hu := (le_add_of_nonneg_right (norm_nonneg _)).trans ((he _ hi).trans hb)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((D i).star X δ e) _).trans
    ((add_le_add hu (hh.trans (mul_le_of_le_one_right hp.1.le H.small))).trans_eq (two_mul e).symm)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
