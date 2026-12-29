module

public import Statement
public import Proofs.CutStage

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transfer of the end estimates to the actual, possibly nonsmooth, current rate -/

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
variable (h : P.CutStage X δ e M r σ η)
include h

theorem left (ha : a ∈ P.regularSet) (hb : b ∈ P.regularSet) (hw : σ ≤ b-a) (v : Vec n) :
    ∃ c : ℝ, |c - P.l a v| ≤ drift M*e*‖v‖ ∧ |c| ≤ inputCost M*‖v‖ ∧
      ‖P.V X δ e b a (v - c • P.r a)‖ ≤
        filterCost M*(1+inputCost M) * Real.exp (-(2*η)/e) * ‖v‖ := by
  obtain ⟨J,hj,hv,hl⟩ := h.at_left ha hb hw
  obtain ⟨c,hc,hc',hh⟩ := hj.left h.small v
  rw [hl] at hc
  rw [hv] at hh
  refine ⟨c,hc,hc',?_⟩
  have ht := J.domain (right_mem_Icc.mpr J.span.le)
  obtain ⟨d,hd,hd'⟩ := h.change ha.1 ⟨J.span.le,ht.2⟩
  have hu := h.uniform _ ht b ⟨by linarith only [hw],hb.1.2⟩
  rw [h.chain ha.1 ht hb.1,hd',smul_apply]
  apply (ContinuousLinearMap.le_of_opNorm_le _ hu _).trans
  rw [norm_smul,Real.norm_of_nonneg hd.1.le]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hd.2 hh (norm_nonneg _)
    (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← h.absorb (show a+σ-a=σ by ring)]
  exact le_of_eq (by ring)

theorem right (ha : a ∈ P.regularSet) (hb : b ∈ P.regularSet) (hw : σ ≤ b-a) (v : Vec n) :
    let z := P.V X δ e b a v
    ‖z - P.l b z • P.r b‖ ≤
      filterCost M*(e*|P.l b z| + Real.exp (-(2*η)/e) * ‖v‖) := by
  obtain ⟨J,hj,hv,hl⟩ := h.at_right ha hb hw
  have ht := J.domain (left_mem_Icc.mpr J.span.le)
  obtain ⟨d,hd,hd'⟩ := h.change ht ⟨J.span.le,hb.1.2⟩
  have hu := h.uniform _ ha.1 (b-σ) ⟨by linarith only [hw],ht.2⟩
  dsimp only
  rw [h.chain ha.1 ht hb.1,hd',smul_apply,← hl,← hv]
  let w := P.V X δ e (b-σ) a v
  let y := plain P X δ e b (b-σ) w
  change ‖J.Q b (d • y)‖ ≤ filterCost M*(e*|J.L b (d • y)| + _)
  rw [Q_smul,norm_smul,Real.norm_of_nonneg hd.1.le,map_smul,smul_eq_mul,abs_mul,abs_of_pos hd.1]
  apply (mul_le_mul_of_nonneg_left (hj.right w) hd.1.le).trans
  have hw' : ‖w‖ ≤ Real.exp (η/e)*‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ hu v
  have hh := mul_le_mul hd.2 hw' (norm_nonneg w) (Real.exp_pos _).le
  rw [← h.absorb (show b-(b-σ)=σ by ring)]
  have hc := filter_pos h.stage.data.pos
  have hp := tail_pos (Arc.factor M) e (b-σ) b
  dsimp only [y]
  linarith only [mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ filterCost M*tail (Arc.factor M) e (b-σ) b)]

def price (M : ℝ) := filterCost M * (1+2*inputCost M) + drift M

omit h in
theorem price_pos (hm : 0 < M) : 0 < price M := by
  have := filter_pos hm
  have := input_pos hm
  have := drift_pos hm
  unfold price
  positivity

omit h in
theorem split (B : Op n) (v w z : Vec n) (c D d : ℝ) :
    B v - D • d • z =
      B (v - c • w) + c • (B w - D • z) + (D*(c-d)) • z := by
  rw [map_sub,map_smul]
  module

theorem transfer (ha : a ∈ P.regularSet) (hb : b ∈ P.regularSet) (hw : σ ≤ b-a) :
    let B := P.V X δ e b a
    let D := P.l b (B (P.r a))
    ‖B - D • outer (P.r b) (P.l a)‖ ≤
      price M * (e*|D| + Real.exp (-(2*η)/e)) := by
  intro B D
  have hv := (h.stage.row _ ha).2.2
  have hz := (h.stage.row _ hb).2.2
  have hm := h.stage.data.pos
  have hp := price_pos hm
  have he := h.stage.data.small.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  obtain ⟨c,hc,hc',hl⟩ := h.left ha hb hw v
  have hr := h.right ha hb hw (P.r a)
  rw [hv,mul_one] at hr
  change ‖B v - D • P.l a v • P.r b‖ ≤ _
  rw [split B v (P.r a) _ c]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,hz,mul_one]
  have hi := input_pos hm
  have hf := filter_pos hm
  have hd := drift_pos hm
  apply le_trans (add_le_add (add_le_add hl (mul_le_mul hc' hr (norm_nonneg _) (by positivity)))
      (mul_le_mul_of_nonneg_left hc (abs_nonneg D)))
  dsimp only [price,B,D]
  linarith only [
    show 0 ≤ filterCost M * (1+inputCost M) * e *
      |P.l b (P.V X δ e b a (P.r a))| * ‖v‖ by positivity,
    show 0 ≤ drift M * Real.exp (-(2*η)/e) * ‖v‖ by positivity]

end CutStage

end Passage
end ReturnLaws
