module

public import Statement
public import Proofs.BranchDominance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The three alternatives for a negative right-hand side -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem real_criterion (hk : 0 < k) (hc : slope d c = 0)
    (hi : (selected d a).im = 0) :
    c ≤ (selected d a).re ∧ value d (selected d a).re = a := by
  have ht := top hk d a
  refine ⟨ht.critical_le hk hc,?_⟩
  apply Complex.ofReal_injective
  rw [← real_value,show ((selected d a).re:ℂ) = selected d a from Complex.ext rfl hi.symm,ht.root]

theorem central_pair (hk : 2 ≤ k) (ha : a < 0) :
    0 < (selected (fun _ : Fin k => 0) a).im := by
  let d := fun _ : Fin k => (0:ℝ)
  have hs : slope d 0 = 0 := by
    have he : product d = fun z => z^k := by ext1 z; simp [product,d]
    have hh := (strict d 0).hasDerivAt
    rw [he] at hh
    exact (hh.unique (hasDerivAt_pow k 0)).trans (by rw [zero_pow (by omega),mul_zero])
  have ht := (selection (by omega) d a).2 rfl
  apply lt_of_le_of_ne ht
  intro hi
  have hv := real_criterion (d := d) (c := 0) (by omega) (by simpa using hs) hi.symm
  have he : 0 ≤ value d (selected d a).re := Finset.prod_nonneg fun _ _ => by
    simpa [d] using hv.1
  exact ha.not_ge (he.trans_eq hv.2)

namespace Valley
variable (hv : Valley d i c)
include hv

theorem pair (hk : 2 ≤ k) (ha : a < value d c) : 0 < (selected d a).im := by
  refine lt_of_le_of_ne ((selection (by omega) d a).2 rfl) ?_
  intro hi
  obtain ⟨hl,he⟩ := real_criterion (by omega) hv.critical hi.symm
  rcases le_total (selected d a).re (d i) with h|h
  · exact ha.not_ge ((hv.least _ hl h).trans_eq he)
  have hn : 0 ≤ value d (selected d a).re := by
    apply Finset.prod_nonneg
    intro j _
    apply sub_nonneg.mpr
    rcases eq_or_ne j i with rfl|hj
    · exact h
    exact (hv.lower j hj).le.trans hl
  exact (ha.trans hv.neg).not_ge (hn.trans_eq he)

theorem turn (hk : 2 ≤ k) (ha : a = value d c) :
    selected d a = c ∧ (equation d a).rootMultiplicity (selected d a) = 2 := by
  have he := hv.winner hk le_rfl hv.upper ha.symm
  rw [he]
  exact ⟨rfl,double (by omega) (by rw [real_value,ha]) hv.critical hv.curvature⟩

theorem exterior (hk : 2 ≤ k) (ha : value d c < a) (hn : a < 0) :
    (selected d a).im = 0 ∧ (equation d a).rootMultiplicity (selected d a) = 1 := by
  obtain ⟨x,hx,hv'⟩ := intermediate_value_Icc hv.upper.le (continuous_value d).continuousOn
    (show a ∈ Icc (value d c) (value d (d i)) by rw [value_zero]; exact ⟨ha.le,hn.le⟩)
  have hx' := hx.2.lt_of_ne (by intro he; rw [he,value_zero] at hv'; exact hn.ne' hv')
  have hx₀ := hx.1.lt_of_ne (by intro he; rw [← he] at hv'; exact ha.ne hv')
  rw [hv.winner hk hx.1 hx' hv']
  exact ⟨rfl,simple (by omega) (by rw [real_value,hv']) (hv.slope_right hx₀ hx')⟩
end Valley

end Branch
end ReturnLaws
