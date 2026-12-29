module

public import Statement
public import Proofs.WindowCap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Back transformation of the normalized wave and its endpoint error -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

theorem op_smul_sub (r : ℝ) (X Y : Op n) : r • (X-Y) = r • X - r • Y := smul_sub r X Y

theorem triple (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ K) (hT : ‖T‖ ≤ C) :
    ‖A*B*T‖ ≤ M*K*C := by
  have ha := (norm_nonneg _).trans hA
  have hb := (norm_nonneg _).trans hB
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hA hB (norm_nonneg _) ha)) hT (norm_nonneg _) (by positivity))

theorem exponential_triple (hx : x ≤ y) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ K) (hT : ‖T‖ ≤ M) :
    ‖Real.exp x • (A*B*T)‖ ≤ Real.exp y * (M*K*M) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr hx) (triple hA hB hT) (norm_nonneg _) (Real.exp_pos _).le

def change (W : Window n) (f : ℝ → Op n) (η t s : ℝ) (B : Op 2) :=
  Real.exp ((∫ x in s..t, W.discrepancy f η x)/η) •
    ((W.state f η t).inverse * B * W.state f η s)

def pairModel (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  W.change f η W.b W.a (Airy.bridge (W.Q f η) W.a W.b η)

structure Transfer (W : Window n) (f : ℝ → Op n) (η C : ℝ) : Prop where
  bound : Cap (W.pairFlow f η) η W.a W.b C
  last : ‖W.pairFlow f η W.b W.a - W.pairModel f η‖ ≤ C*η

theorem Family.change_bound (h : W.Family F) : ∃ M > 0, ∀ᶠ q in approach,
    OnPairs W.a W.b fun s t => ∀ B : Op 2,
      ‖W.change (F q.1) q.2 t s B‖ ≤ M*‖B‖ := by
  obtain ⟨K,_,hk⟩ := h.cost
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and h.states).exists
  refine ⟨Real.exp K*M*M,by positivity,?_⟩
  filter_upwards [hm,hk.filter_mono approach_le,step_pos] with q ht hg he s hs t hb B
  have hu : t ∈ Icc W.a W.b := ⟨hs.1.trans hb.1,hb.2⟩
  have hh := (div_le_iff₀ he).mpr ((le_abs_self _).trans (hg he s hs t hb))
  exact (exponential_triple hh (ht t hu).2 (le_refl ‖B‖) (ht s hs).1).trans_eq (by ring)

theorem Family.transfer (h : W.Family F) : ∃ C > 0, ∀ᶠ q in approach,
    W.Transfer (F q.1) q.2 C := by
  obtain ⟨K,hK,hk⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((h.cut_weight (Or.inl rfl)).and (h.cut_weight (Or.inr rfl)))).exists
  obtain ⟨M,hM,hm⟩ := h.change_bound
  obtain ⟨C,hC,hc⟩ := h.wave_bound
  have hp := one_pos.trans_le hK
  refine ⟨M*C*K*K,by positivity,?_⟩
  filter_upwards [h.intervals,hm,hc,hk.1,hk.2] with q hi hg hu hl hr
  have he := hi.pos
  constructor
  · intro s hs t ht
    rw [hi.convertible hs ⟨hs.1.trans ht.1,ht.2⟩]
    apply (hg s hs t ht _).trans
    apply (mul_le_mul_of_nonneg_left (hu.flow s hs t ht) hM.le).trans
    have ha := (wt_bound (W.potential F q) he s).1
    have hb := (wt_bound (W.potential F q) he t).1
    have hd := mul_le_mul_of_nonneg_left (wt_edge he hK hr t) hC.le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hd (wt_edge he hK hl s) ha.le
      ((mul_pos hC hb).le.trans hd)) hM.le).trans_eq (by ring)
  have ha := left_mem_Icc.mpr h.span.le
  have hb := right_mem_Icc.mpr h.span.le
  rw [hi.convertible ha hb,pairModel,change,← op_smul_sub,← sub_mul,← mul_sub]
  apply (hg _ ha _ hb _).trans
  apply (mul_le_mul_of_nonneg_left hu.last hM.le).trans
  have hb' : 1 ≤ K*K := one_le_mul_of_one_le_of_one_le hK hK
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ M*(C*q.2)) hb').trans_eq (by ring)

end Window
end ReturnLaws
