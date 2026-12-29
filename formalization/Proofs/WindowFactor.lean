module

public import Statement
public import Proofs.WindowLink

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform control of both the signed factors and their reciprocals -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

structure Factor (x M : ℝ) : Prop where
  ne : x ≠ 0
  high : |x| ≤ M
  back : |x⁻¹| ≤ M

namespace Factor

theorem pos (h : Factor x M) : 0 < M := (abs_pos.mpr h.ne).trans_le h.high

theorem low (h : Factor x M) : M⁻¹ ≤ |x| := by
  have he := h.back
  rw [abs_inv] at he
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (abs_pos.mpr h.ne)) he

theorem mono (h : Factor x M) (he : M ≤ K) : Factor x K :=
  ⟨h.ne,h.high.trans he,h.back.trans he⟩

theorem one : Factor 1 1 := ⟨one_ne_zero,by simp,by simp⟩

theorem inv (h : Factor x M) : Factor x⁻¹ M :=
  ⟨inv_ne_zero h.ne,h.back,by rw [inv_inv]; exact h.high⟩

theorem mul (h : Factor x M) (g : Factor y K) : Factor (x*y) (M*K) := by
  refine ⟨mul_ne_zero h.ne g.ne,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul h.high g.high (abs_nonneg _) h.pos.le
  rw [mul_inv,abs_mul]
  exact mul_le_mul h.back g.back (abs_nonneg _) h.pos.le

theorem div (h : Factor x M) (g : Factor y K) : Factor (x/y) (M*K) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem exponential (hx : |x| ≤ M) : Factor (Real.exp x) (Real.exp M) := by
  refine ⟨(Real.exp_pos _).ne',?_,?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_abs_self _ |>.trans hx)
  rw [← Real.exp_neg,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hx)

theorem of_cont {E : Type} [NormedAddCommGroup E] {u : E → ℝ}
    (hu : ContinuousAt u 0) (hx : 0 < u 0) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ q in 𝓝 0, 0 < u q ∧ Factor (u q) M := by
  filter_upwards [point_bound hu,point_bound (hu.inv₀ hx.ne')] with M hM hK
  filter_upwards [hu.eventually (lt_mem_nhds hx),hM,hK] with q hq ha hb
  exact ⟨hq,hq.ne',ha,hb⟩

end Factor

namespace Family
variable (h : W.Family F)
include h

theorem ratio_bound : ∀ᶠ M : ℝ in atTop, ∀ᶠ q : Param in 𝓝 0,
    0 < W.ratio (F q.1) q.2 ∧ Factor (W.ratio (F q.1) q.2) M := by
  have ha := h.cut_positive (.inl rfl)
  have hb := h.cut_positive (.inr rfl)
  have hp := div_pos ha hb
  apply Factor.of_cont (u := fun q : Param => W.ratio (F q.1) q.2) _ (Real.rpow_pos_of_pos hp (1/4:ℝ))
  have hv := (h.cut_smooth (h.cut_mem (.inl rfl))).continuousAt.div
    (h.cut_smooth (h.cut_mem (.inr rfl))).continuousAt hb.ne'
  exact hv.rpow_const (Or.inl hp.ne')

theorem strength_bound : ∃ M > 0, ∀ᶠ q in approach,
    0 < W.strength (F q.1) q.2 ∧ Factor (W.strength (F q.1) q.2) M := by
  obtain ⟨M,hM,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and h.ratio_bound).exists
  obtain ⟨K,_,hh⟩ := h.H_bound
  refine ⟨Real.exp K*M,by positivity,?_⟩
  filter_upwards [hr.filter_mono approach_le,hh.filter_mono approach_le,step_pos] with q hp hq he
  exact ⟨mul_pos (Real.exp_pos _) hp.1,(Factor.exponential (hq he)).mul hp.2⟩

end Family

end Window
end ReturnLaws
