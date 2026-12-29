module

public import Statement
public import Proofs.FeedTransfer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Logarithmic size of the input and terminal tests of the contacted trajectory -/

namespace ScaleLimit
variable {A f g : ℝ → ℝ} {c : ℝ}

theorem log_product (ha : Small fun e => A e ≠ 0)
    (hl : Tendsto (fun e => e * Real.log |A e|) (𝓝[>] 0) (𝓝 0))
    (hc : c ≠ 0) (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (heq : Small fun e => f e = A e * g e) :
    (Small fun e => f e ≠ 0) ∧ Tendsto (fun e => e * Real.log |f e|) (𝓝[>] 0) (𝓝 0) := by
  have hh := hg.eventually_ne hc
  constructor
  · filter_upwards [ha,hh,heq] with e he he' h
    rw [h]
    exact mul_ne_zero he he'
  have ht := hl.add (id_zero.mul (hg.abs.log (abs_pos.mpr hc).ne'))
  rw [zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards [ha,hh,heq] with e he he' h
  rw [h,abs_mul,Real.log_mul (abs_pos.mpr he).ne' (abs_pos.mpr he').ne',mul_add]

theorem log_positive_part (h : Tendsto (fun e => e * Real.log (f e)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => e * max (Real.log (f e)) 0) (𝓝[>] 0) (𝓝 0) := by
  have ht := h.max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_self] at ht
  apply ht.congr'
  filter_upwards [pos] with e he
  rw [mul_max_of_nonneg _ _ he.le,mul_zero]

end ScaleLimit
namespace Contact
open Moving
variable {d n : ℕ} {P : Contact d} {e a b x L δ C : ℝ} {A : ℝ → ℝ}
namespace Regular
variable (h : P.Regular n)

theorem divided_limit (ht : Small fun e => ∀ x ∈ Icc P.u P.v,
    ‖P.divided A e x - P.flowScale x • P.r x‖ ≤ L*e) (hx : x ∈ Icc P.u P.v) :
    Tendsto (fun e => P.divided A e x) (𝓝[>] 0) (𝓝 (P.flowScale x • P.r x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (ht.mono fun _ he => he x hx)
  simpa only [mul_zero] using ScaleLimit.id_zero.const_mul L

include h in
theorem tests (ha : Small fun e => A e ≠ 0)
    (hl : Tendsto (fun e => e * Real.log |A e|) (𝓝[>] 0) (𝓝 0))
    (ht : Small fun e => ∀ x ∈ Icc P.u P.v,
      ‖P.divided A e x - P.flowScale x • P.r x‖ ≤ L*e) :
    P.Controlled := by
  have hu := left_mem_Icc.mpr h.uv.le
  have hv := right_mem_Icc.mpr h.uv.le
  have hh := (divided_limit ht hu).norm
  rw [norm_smul,(h.data hu).2.1.2,mul_one,Real.norm_of_nonneg (P.scale_pos _).le] at hh
  have he : Tendsto (fun e => e * Real.log |(|A e|)|) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [abs_abs] using hl
  have hs := ScaleLimit.log_product (A := fun e => |A e|) (f := fun e => ‖P.Z e P.u‖)
    (ha.mono fun _ he => (abs_pos.mpr he).ne') he (P.scale_pos _).ne' hh
    (ha.mono fun _ he => P.norm_divided he _)
  have hb := ((P.l P.v).continuous.tendsto _).comp (divided_limit ht hv)
  rw [map_smul,(h.data hv).2.1.1.2.2,smul_eq_mul,mul_one] at hb
  refine ⟨ScaleLimit.log_positive_part ?_,ScaleLimit.log_product ha hl
    (P.scale_pos _).ne' hb ?_⟩
  · simpa only [abs_norm] using hs.2
  filter_upwards [ha] with e he
  rw [D,← P.times_divided he P.v,map_smul]
  rfl

end Regular

end Contact
end ReturnLaws
