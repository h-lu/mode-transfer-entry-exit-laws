module

public import Statement
public import Proofs.ContactClock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The physical decision, clock and first polynomial cell, with common constants -/

open Moving ScaleLimit
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

namespace Regular
variable (h : P.Regular n)
include h

theorem decision (hc : P.Controlled) (hδ : 0 < δ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) :
    ∃ B > 0, ∃ ξ > 0, ∀ C ≥ B, ∀ tol > 0, Small fun e => P.Decision n δ T e C ξ tol := by
  obtain ⟨M,hM,ho⟩ := h.observed hc hδ hT ht
  obtain ⟨ξ,hξ,hearly⟩ := h.early_exp hc (Ioo_subset_Ico_self (ht.left hT))
  obtain ⟨L,hL,hl⟩ := ht.lip
  obtain ⟨K,hK,hk⟩ := Cell.extrapolate n
  have hL' := zero_lt_one.trans_le hL
  have ha := abs_pos.mpr h.leading
  let A := |(n.factorial : ℝ) * P.α n|
  let D := 2*M/A
  have hA : 0 < A := abs_pos.mpr (mul_ne_zero (by positivity) h.leading)
  let B := max (max 2 L) (8*K*D)
  have h₂ : 2 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨B,zero_lt_two.trans_le h₂,ξ,hξ,?_⟩
  intro C hC tol htol
  have hL'' : L ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans hC
  have hD : 8*K*D ≤ C := (le_max_right _ _).trans hC
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [ho,hearly,h.linear,(h.flat hc hδ M).eventually_lt_const (mul_pos ha (pow_pos hT n)),
    h.zeros_close hc hδ M T (div_pos htol hL'), mul_small M (half_pos hA),
    mul_small D hhalf,mul_small (4*D*(K+1)) hhalf] with e hob he hlin hf hz h₁ hη hη'
  have hdata := hob.logs.cell δ hA h₁.le (hη.trans (by norm_num))
  have hfin := Cell.finite_knots hdata.diff hdata.nonzero
  have hed := h.endpoint_test hob hf
  refine ⟨hlin,hob.early,fun x hx => (he x hx).trans
    (mul_le_mul_of_nonneg_right (h₂.trans hC) (Real.exp_pos _).le),hob.pos,hob.logs.zero,
    fun s hs => ⟨(hob.form s hs).1,(hob.form s hs).2,hob.eq hs,hob.level_eq s⟩,
    Cell.count hdata.diff hdata.nonzero,hfin,hed.1,hed.2,?_⟩
  intro t hhit
  have h₀ := hhit.2.1
  have ht' : t ∈ Ioc (-T) T := ⟨hhit.1.1.lt_of_ne fun ht' =>
    hob.start.ne (ht' ▸ h₀),hhit.1.2⟩
  obtain ⟨l,r,hinit,hI⟩ := Cell.initial h.order hob.cont hfin ht' h₀ (hob.before hhit)
  refine ⟨?_,hob.direction hhit,ht.clock hob.logs.small hhit.1 hl hL'',l,r,hinit,hI,?_⟩
  · have hloc := (lt_div_iff₀' hL').mp (hz hob.logs t ⟨hhit.1,h₀⟩)
    have hh := hl _ hhit.1 0 hob.logs.center
    rw [ht.2.1,sub_zero] at hh
    exact hh.trans_lt hloc
  intro hi
  have hf' := hob.before hhit l ⟨hinit.1.2.1.1.1,hi.1⟩
  exact hdata.approx hinit.1 hi h₀ hf' hK hk hob.logs.small hη.le
    (by change 4*(D*e)*(K+1) ≤ 1/2; linarith only [hη']) hD

end Regular
end Contact
end ReturnLaws

