module

public import Statement
public import Proofs.PhysicalWindowMap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A uniform column lower bound and a relative norm estimate for arbitrary incident vectors -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

omit hc in
theorem relative_norm {X : Op n} {Y : Vec n} {V : Vec n} {D L : ℝ}
    (hD : D ≠ 0) (hL : 0 < L) (ha : 0 < α)
    (hM : 0 < M)
    (hy : L * α * |D| ≤ ‖Y‖) (hx : ‖X V - Y‖ ≤ M*α*η) :
    0 < ‖Y‖ ∧ |‖X V‖/‖Y‖ - 1| ≤ (M/L)*η/|D| := by
  have hd := abs_pos.mpr hD
  have hp := lt_of_lt_of_le (mul_pos (mul_pos hL ha) hd) hy
  refine ⟨hp,?_⟩
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
  have hb := (abs_norm_sub_norm_le (X V) Y).trans hx
  refine (div_le_div₀ (abs_nonneg _ |>.trans hb) hb (by positivity) hy).trans_eq ?_
  field_simp

theorem bounded_sections (hh : 0 < h) :
    ∃ M > 0, ∀ u v, G.Ends a b h u v →
      ‖G.row 0 u‖ ≤ M ∧ ‖G.row 0 v‖ ≤ M ∧ ‖G.column 0 u‖ ≤ M ∧ ‖G.column 0 v‖ ≤ M ∧
      M⁻¹ ≤ ‖G.column 0 v‖ ∧ G.test 0 u v (G.Tstar 0 u v) = 1 := by
  obtain ⟨L,_,hL⟩ := hc.short.window_scale
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hc.short.endpoints hh (1/(k:ℝ)) L)).exists
  obtain ⟨e,he⟩ := ((chain_scales hL).eventually hm).exists
  refine ⟨M,hM,?_⟩
  intro u v hu
  obtain ⟨ha,hb⟩ := he u v hu
  refine ⟨ha.row,hb.row,ha.col,hb.col,?_,
    Ends.test_id ha.valid hb.valid ha.split hb.split hc.short.subdim⟩
  have ht := (G.row 0 v).le_of_opNorm_le hb.row (G.column 0 v)
  have hj : G.row 0 v (G.column 0 v) = 1 := hb.valid.pairing hb.split hc.short.subdim
  rw [hj,norm_one] at ht
  rwa [inv_le_iff_one_le_mul₀ hM,mul_comm]

end Chain

end Graded
end ReturnLaws
