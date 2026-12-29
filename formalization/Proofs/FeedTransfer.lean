module

public import Statement
public import Proofs.FeedLine
public import Proofs.ContactHeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Normalized contact evolution for arbitrary signed nonzero input amplitudes -/

namespace Contact
open Moving
variable {d n : ℕ} {P : Contact d} {e a b x L δ C : ℝ} {A : ℝ → ℝ}

def flowScale (P : Contact d) (x : ℝ) := Real.exp (∫ t in P.u..x, P.transport t)

theorem scale_pos (P : Contact d) (x : ℝ) : 0 < P.flowScale x := Real.exp_pos _

def divided (P : Contact d) (A : ℝ → ℝ) (e x : ℝ) := (A e)⁻¹ • P.Z e x

theorem times_divided (P : Contact d) (ha : A e ≠ 0) (x : ℝ) :
    A e • P.divided A e x = P.Z e x := smul_inv_smul₀ ha _

theorem norm_divided (P : Contact d) (ha : A e ≠ 0) (x : ℝ) :
    ‖P.Z e x‖ = |A e| * ‖P.divided A e x‖ := by
  rw [← P.times_divided ha x,norm_smul,Real.norm_eq_abs]

theorem initial_divided (P : Contact d) (ha : A e ≠ 0)
    (ht : ‖P.Z e P.u - A e • P.r P.u‖ ≤ C*e*|A e|) :
    ‖P.divided A e P.u - P.r P.u‖ ≤ C*e := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
  rw [← Real.norm_eq_abs,← norm_smul,smul_sub,P.times_divided ha,mul_comm,Real.norm_eq_abs]
  exact ht

namespace Regular
variable (h : P.Regular n)
include h

theorem scale (hx : x ∈ Icc P.u P.v) :
    (P.lift P.u)⁻¹ • P.frame.V x = P.flowScale x • P.r x := by
  change (P.lift P.u)⁻¹ • P.lift x • P.r x = _
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (h.transport_integrable (right_mem_Icc.mpr h.uv.le) (left_mem_Icc.mpr h.uv.le))
    (h.transport_integrable (left_mem_Icc.mpr h.uv.le) hx)
  rw [smul_smul,lift,lift,← hi,Real.exp_add,inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  rfl

theorem divided_transfer (hc : 0 < C) (ha : Small fun e => A e ≠ 0)
    (ht : Small fun e => ‖P.Z e P.u - A e • P.r P.u‖ ≤ C*e*|A e|) :
    ∃ L > 0, Small fun e => ∀ x ∈ Icc P.u P.v,
      ‖P.divided A e x - P.flowScale x • P.r x‖ ≤ L*e := by
  obtain ⟨L,hL,hb⟩ := h.forward.track (P.lift P.u)⁻¹ hc
  refine ⟨L,hL,?_⟩
  filter_upwards [hb,h.Z_flow,ha,ht] with e he hy he₀ he₁ x hx
  have hh := P.initial_divided he₀ he₁
  rw [← h.scale hx]
  refine he _ (hy.scale (A e)⁻¹) ?_ _ hx
  rw [h.scale (left_mem_Icc.mpr h.uv.le)]
  simpa only [divided,flowScale,intervalIntegral.integral_same,Real.exp_zero,one_smul] using hh

theorem height_transfer (ha : A e ≠ 0) (hδ : 0 < δ)
    (ht : ‖P.divided A e P.b - P.flowScale P.b • P.r P.b‖ ≤ L*e) :
    |P.height δ e / (|A e| / δ * P.flowScale P.b) - 1| ≤ (L/P.flowScale P.b)*e := by
  have hx := P.scale_pos P.b
  have hb := (h.data h.center).2.1.2
  have hh := (abs_norm_sub_norm_le _ _).trans ht
  rw [norm_smul,hb,mul_one,Real.norm_of_nonneg hx.le] at hh
  have := abs_pos.mpr ha
  rw [Contact.height,← h.center_Z,P.norm_divided ha]
  rw [show |A e| * ‖P.divided A e P.b‖ / δ / (|A e| / δ * P.flowScale P.b) - 1 =
    (‖P.divided A e P.b‖ - P.flowScale P.b)/P.flowScale P.b by field_simp,
    abs_div,abs_of_pos hx,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh hx.le

end Regular

end Contact
end ReturnLaws
