module

public import Statement
public import Proofs.WindowFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Endpoint product with the exact current scalar and the zero-order frame -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

def main (W : Window n) (f : ℝ → Op n) (η : ℝ) :=
  (W.cosine f η * W.strength f η) • W.link f 0

theorem main_error (ha : 0 ≤ W.Q f η W.a) (hb : 0 ≤ W.Q f η W.b)
    (hc : W.Transfer f η C) (hk : Factor (W.strength f η) K)
    (hm : ‖W.link f η - W.link f 0‖ ≤ M*η) :
    ‖W.pairFlow f η W.b W.a - W.main f η‖ ≤ (C+2*K*M)*η := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W.pairModel f η) _).trans
  rw [add_mul,mul_assoc (2*K) M]
  apply add_le_add hc.last
  rw [pairModel_eq ha hb,main,← op_smul_sub,norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (mul_le_mul (W.cos_bound f η) hk.high (abs_nonneg _) (by norm_num))
    hm (norm_nonneg _) (by have := hk.pos; positivity)

theorem observed_factor {v : Vec n} {w : Row n} (hc : W.Cyclic f t)
    (hu : UnitLine (f t) (absc (f t)) v w)
    (hm : ‖W.incident f t‖ ≤ M) (hp : ‖W.p t‖ ≤ M) : Factor (W.p t v) M := by
  have hn := hc.observed hu
  refine ⟨hn,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    simpa only [hu.2,mul_one] using (W.p t).le_of_opNorm_le hp v
  have he : (W.p t v)⁻¹ • v = W.incident f t :=
    (congrArg ((W.p t v)⁻¹ • ·) (hc.column hu.1.1)).trans (inv_smul_smul₀ hn _)
  rw [← he,norm_smul,hu.2,mul_one,Real.norm_eq_abs] at hm
  exact hm

namespace Family
variable (h : W.Family F)
include h

theorem incident_cont (ht : t ∈ Icc W.a W.b) : ContinuousAt (fun r => W.incident (F r) t) 0 := by
  have hb := fix_x (A := fun r => W.basis (F r)) (t := t) (h.frame ht).self_of_nhds.2
  have hf := (fix_x (h.smooth t ht).self_of_nhds).continuousAt
  have hl := (absc_continuous (by have := h.rank; omega : 0 < n)).continuousAt.comp hf
  have hu : ContinuousAt (fun r => ray (F r) t) 0 := by
    simp only [ray,Airy.planeVec,one_smul]
    exact continuousAt_const.add (hl.smul continuousAt_const)
  exact hb.continuousAt.clm_apply (continuousAt_const.clm_apply hu)

theorem amplitude (ht : t ∈ Icc W.a W.b) : ∀ᶠ M : ℝ in atTop, ∀ᶠ q in approach,
    ∀ v w, UnitLine (F q.1 t) (absc (F q.1 t)) v w → Factor (W.p t v) M := by
  filter_upwards [point_bound (h.incident_cont ht),eventually_ge_atTop ‖W.p t‖] with M hm hp
  have hl : Tendsto Prod.fst approach (𝓝 (0:ℝ)) := continuousAt_fst.tendsto.mono_left approach_le
  filter_upwards [hl.eventually hm,(h.reduction 3).filter_mono approach_le] with q hu hc v w hv
  exact observed_factor (hc.2 t ht) hv hu hp

theorem end_approx : ∃ M > 0, ∀ᶠ q in approach,
    ‖W.pairFlow (F q.1) q.2 W.b W.a - W.main (F q.1) q.2‖ ≤ M*q.2 := by
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and h.link_freeze).exists
  obtain ⟨K,hK,hk⟩ := h.strength_bound
  obtain ⟨C,hC,hc⟩ := h.transfer
  refine ⟨C+2*K*M,by positivity,?_⟩
  filter_upwards [hm,hk,hc,(h.positive_near (.inl rfl)).filter_mono approach_le,
    (h.positive_near (.inr rfl)).filter_mono approach_le] with q hd hk hc ha hb
  exact main_error ha.le hb.le hc hk.2 hd

end Family

end Window
end ReturnLaws
