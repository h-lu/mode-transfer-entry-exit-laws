module

public import Statement
public import Proofs.BranchMultiplicity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A critical point at the negative minimum of the highest gap -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def value (d : Fin k → ℝ) (x : ℝ) := ∏ j, (x-d j)
def balance (d : Fin k → ℝ) (x : ℝ) := ∑ j, (x-d j)⁻¹

theorem real_value (d : Fin k → ℝ) (x : ℝ) : product d x = ↑(value d x) :=
  product_real d x

theorem continuous_value (d : Fin k → ℝ) : Continuous (value d) := by unfold value; fun_prop

theorem value_zero (d : Fin k → ℝ) (j : Fin k) : value d (d j) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)

theorem slope_real (hx : value d x ≠ 0) :
    slope d x = ↑(balance d x * value d x : ℝ) := by
  have hn := (real_value d x).trans_ne (Complex.ofReal_ne_zero.mpr hx)
  rw [sum_formula hn,real_value,balance]
  push_cast
  rfl

theorem gap_neg (hi : x < d i) (hl : ∀ j, j ≠ i → d j < x) : value d x < 0 := by
  rw [value,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hi)
    (Finset.prod_pos fun j hj => sub_pos.mpr (hl j (Finset.mem_erase.mp hj).1))

structure Valley (d : Fin k → ℝ) (i : Fin k) (c : ℝ) : Prop where
  lower : ∀ j, j ≠ i → d j < c
  upper : c < d i
  zero : balance d c = 0
  least : ∀ x, c ≤ x → x ≤ d i → value d c ≤ value d x

theorem Valley.neg (hv : Valley d i c) : value d c < 0 := gap_neg hv.upper hv.lower

theorem Valley.critical (hv : Valley d i c) : slope d c = 0 := by
  rw [slope_real hv.neg.ne,hv.zero,zero_mul,Complex.ofReal_zero]

theorem exists_valley (hk : 2 ≤ k) (hd : ∀ j, j ≠ i → d j < d i) :
    ∃ c, Valley d i c := by
  have hs : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj,hu⟩ := Finset.exists_max_image _ d hs
  have hh := hd j (Finset.mem_erase.mp hj).1
  obtain ⟨x,hx,hx'⟩ := exists_between hh
  have hn := gap_neg hx' (fun l hl => (hu l (Finset.mem_erase.mpr
    ⟨hl,Finset.mem_univ _⟩)).trans_lt hx)
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hh.le)
    (continuous_value d).continuousOn
  have ht : value d c < 0 := (hm (show x ∈ Icc (d j) (d i) from ⟨hx.le,hx'.le⟩)).trans_lt hn
  have hl : d j < c := hc.1.lt_of_ne fun h => ht.ne (h ▸ value_zero d j)
  have hr : c < d i := hc.2.lt_of_ne fun h => ht.ne (h ▸ value_zero d i)
  refine ⟨c,fun l he => (hu l (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)).trans_lt hl,
    hr,?_,fun y hy hy' => hm ⟨hl.le.trans hy,hy'⟩⟩
  have he := hm.isLocalMin (Icc_mem_nhds hl hr)
  have hq : HasDerivAt (value d) (balance d c * value d c) c := by
    simpa only [real_value,slope_real ht.ne,Complex.ofReal_re] using!
      (strict d (c:ℂ)).hasDerivAt.real_of_complex
  exact (mul_eq_zero.mp (he.hasDerivAt_eq_zero hq)).resolve_right ht.ne

end Branch
end ReturnLaws
