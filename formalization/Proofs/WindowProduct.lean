module

public import Statement
public import Proofs.WindowReconstruct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Control of the three endpoint factors and of their product -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

namespace Near

theorem nonneg (h : Near A B η M) : 0 ≤ M := (norm_nonneg _).trans h.now

theorem of_base (he : 0 < η) (hu : η ≤ 1) (hb : ‖B‖ ≤ K) (hm : 0 ≤ M)
    (hd : ‖A-B‖ ≤ M*η) : Near A B η (M+K) := by
  have hk := (norm_nonneg _).trans hb
  refine ⟨(norm_le_norm_sub_add A B).trans (add_le_add
    (hd.trans (mul_le_of_le_one_right hm hu)) hb),
    hb.trans (le_add_of_nonneg_left hm),?_⟩
  exact hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk) he.le)

theorem symm (h : Near A B η M) : Near B A η M := ⟨h.base,h.now,by rw [norm_sub_rev]; exact h.diff⟩

theorem mul (h : Near A B η M) (k : Near T U η K) :
    Near (A*T) (B*U) η (2*M*K) := by
  have hm := h.nonneg
  have hk := k.nonneg
  have hl : M*K ≤ 2*M*K := by nlinarith [mul_nonneg hm hk]
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul h.now k.now (norm_nonneg _) hm).trans hl),
    (norm_mul_le _ _).trans ((mul_le_mul h.base k.base (norm_nonneg _) hm).trans hl),?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A*U) _).trans
  rw [← mul_sub,← sub_mul]
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul h.now k.diff (norm_nonneg _) hm))
    ((norm_mul_le _ _).trans (mul_le_mul h.diff k.base (norm_nonneg _)
      ((norm_nonneg _).trans h.diff)))).trans_eq (by ring)

theorem apply_diff (h : Near A B η M) (v : Vec n) : ‖A v - B v‖ ≤ M*η*‖v‖ :=
  (A-B).le_of_opNorm_le h.diff v

end Near

def endpoint (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  W.basis f W.b * W.blockFlow f η W.b W.a * (W.basis f W.a).inverse

theorem Family.endpoint (h : W.Family F) : ∃ M > 0, ∀ᶠ q in approach,
    Near (flow (F q.1) q.2 W.b W.a) (W.endpoint (F q.1) q.2) q.2 M := by
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and h.bases).exists
  obtain ⟨M,hM,hm⟩ := h.perturbation
  obtain ⟨C,hC,hc⟩ := h.block_bound
  have ha := left_mem_Icc.mpr h.span.le
  have hb := right_mem_Icc.mpr h.span.le
  refine ⟨2*(2*K*(M+C))*K,by positivity,?_⟩
  filter_upwards [h.regular,hm,hc,hk,step_small] with q hi hr hv hd hu
  have hw := Near.of_base hi.pos hu (hv.full h.span.le) hM.le (hr W.a ha W.b hb)
  rw [hi.restore ha hb]
  exact ((hd W.b hb).1.mul hw).mul (hd W.a ha).2

end Window
end ReturnLaws
