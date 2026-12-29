module

public import Statement
public import Proofs.PhysicalDelay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exclusion through the entire upper tail of the extended loss -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p T H W tol)
include h

theorem restrict_slack (ht : P.b+A*S.α^2 ∈ Icc P.u P.v)
    (hr : M*(|A|+1)*tol < μ) :
    Real.exp (P.pivot δ S.e (P.b+A*S.α^2)/S.e) * Passage.slack τ S.e ≤ S.e := by
  have hm := h.ramp.pos
  have hx := (mul_le_mul_of_nonneg_left h.space (by positivity : 0 ≤ M*(|A|+1))).trans hr.le
  have hh := (abs_le.mp (h.delay_budget ht)).2.trans hx
  apply le_trans _ h.tail
  rw [Passage.slack,Passage.slack,← Real.exp_add,Real.exp_le_exp,← add_div,
    div_le_div_iff_of_pos_right h.tiny.eps]
  linarith only [hh,(abs_le.mp h.oldShift).2,h.budget]

theorem exclude_delayed (hl : ↑(W+M*(|A|+1)+3) < loss S.η T)
    (hs : Real.exp (-1/S.η) ≤ S.η) (hr : M*(|A|+1)*tol < μ)
    (hc : (1+C+C)*tol ≤ δ/4) :
    P.b+A*S.α^2 ∈ Ioo P.u P.v ∧ P.Excludes δ S.e (P.b+A*S.α^2) := by
  have ht := h.delay_inside hr
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨ht,h.exclude _ ht' (fun ha => ?_)⟩
  have hb := h.delayed_factor hl ht' hs
  have hd := h.restrict_slack ht' hr
  have he := h.tiny.eps
  let Y := P.retune f S.e (p*T)
  have hv : |P.amp δ S.e χ| ≤ C*(|Y| + Passage.slack τ S.e)+|Y| := by
    have hu := abs_sub_le (P.amp δ S.e χ) Y 0
    rw [sub_zero,sub_zero] at hu
    exact hu.trans (add_le_add_left (h.matched.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) h.tiny.e_one) _) h.constant.le)) _)
  rw [wave,costReal,neg_mul,sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ he.ne',
    Real.exp_add,Real.exp_log (abs_pos.mpr ha)]
  apply le_trans _ hc
  apply (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
  have h₁ := hb.trans h.fast
  have h₂ := hd.trans (h.tiny.e_eta.trans h.fast)
  unfold Y
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ h.constant.le,
    mul_le_mul_of_nonneg_left h₂ h.constant.le]

end Reading

end Graded
end ReturnLaws
