module

public import Statement
public import Proofs.WindowWave

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One sixth of the loss per free end of a subinterval -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def edge (η a x : ℝ) := if x = a then 1 else boundRoot η
@[simp] theorem edge_self : edge η x x = 1 := ite_eq_left rfl
theorem edge_low (hη : 0 < η) (he : η ≤ 1) (a x : ℝ) : 1 ≤ edge η a x := by
  unfold edge
  split
  · exact le_rfl
  exact root_one hη he

theorem edge_high (hη : 0 < η) (he : η ≤ 1) (a x : ℝ) : edge η a x ≤ boundRoot η := by
  unfold edge
  split
  · exact root_one hη he
  exact le_rfl

def Cap (V : ℝ → ℝ → Op n) (η a b C : ℝ) :=
  OnPairs a b fun s t => ‖V t s‖ ≤ C * edge η b t * edge η a s

theorem Cap.full {V : ℝ → ℝ → Op n} (hv : Cap V η a b C) (hab : a ≤ b) :
    ‖V b a‖ ≤ C := by
  simpa only [edge_self,mul_one] using hv _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab)

theorem Cap.uniform {V : ℝ → ℝ → Op n} (hv : Cap V η a b C) (hC : 0 ≤ C)
    (hη : 0 < η) (he : η ≤ 1) : OnPairs a b fun s t => ‖V t s‖ ≤ C * boundRoot η ^ 2 := by
  intro s hs t ht
  have hu := (zero_le_one.trans (edge_low hη he a s))
  have hp := root_pos hη
  apply (hv s hs t ht).trans
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (edge_high hη he b t) hC) (edge_high hη he a s)
    hu (by positivity)

theorem wt_edge {Q : ℝ → ℝ} (he : 0 < η) (hk : 1 ≤ K)
    (hl : Airy.weight Q η a ≤ K) (t : ℝ) :
    Airy.weight Q η t ≤ K * edge η a t := by
  by_cases ht : t = a
  · simpa only [ht,edge_self,mul_one] using hl
  rw [edge,ite_eq_right ht]
  exact (wt_bound Q he _).2.trans (le_mul_of_one_le_left (root_pos he).le hk)

namespace Family
variable (h : W.Family F)
include h

theorem cut_positive (ht : t = W.a ∨ t = W.b) : 0 < W.potential F 0 t := by
  obtain ⟨ha,_,hb,_,_,_,_,_,hp⟩ := h.turns_zero
  rcases ht with rfl|rfl
  · exact hp _ (Or.inl ⟨le_rfl,ha⟩)
  exact hp _ (Or.inr ⟨hb,le_rfl⟩)

theorem cut_mem (ht : t = W.a ∨ t = W.b) : t ∈ Icc W.a W.b := by
  rcases ht with rfl|rfl
  · exact left_mem_Icc.mpr h.span.le
  exact right_mem_Icc.mpr h.span.le

theorem cut_smooth (ht : t ∈ Icc W.a W.b) :
    ContDiffAt ℝ ∞ (fun q : Param => W.potential F q t) 0 := by
  have hm : ContDiffAt ℝ ∞ (fun q : Param => (q,t)) 0 := contDiffAt_id.prodMk contDiffAt_const
  have hd := (h.coefficients ht).self_of_nhds.smooth.comp 0 (f := fun q : Param => (q,t)) hm
  simpa only [Function.comp_def,Function.uncurry] using hd

theorem cut_weight (ht : t = W.a ∨ t = W.b) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ q in approach, Airy.weight (W.potential F q) q.2 t ≤ K := by
  have hp := half_pos (h.cut_positive ht)
  filter_upwards [eventually_ge_atTop ((W.potential F 0 t/2) ^ (-1/4:ℝ))] with K hK
  filter_upwards [((h.cut_smooth (h.cut_mem ht)).continuousAt.eventually
    (le_mem_nhds (half_lt_self (h.cut_positive ht)))).filter_mono approach_le,step_pos] with q hq he
  exact (Real.rpow_le_rpow_of_nonpos hp
    ((hq.trans (le_abs_self _)).trans (le_add_of_nonneg_right
      (Real.rpow_nonneg he.le _))) (by norm_num : (-1/4:ℝ) ≤ 0)).trans hK

end Family

end Window
end ReturnLaws
