module

public import Statement
public import Proofs.WindowProjection
public import Proofs.WindowBridge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Subinterval bounds for the full block diagonal system -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded

theorem Cap.mono {V : ℝ → ℝ → Op n} (hv : Cap V η a b C) (he : 0 < η) (hu : η ≤ 1)
    (hm : C ≤ M) : Cap V η a b M := by
  intro s hs t ht
  exact (hv s hs t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (zero_le_one.trans (edge_low he hu b t))) (zero_le_one.trans (edge_low he hu a s)))

theorem Cap.extend {U V : ℝ → ℝ → Op n} (hv : Cap V η a b C) (he : 0 < η) (hu : η ≤ 1)
    (hm : 0 < M) (hw : OnPairs a b fun s t => ‖U t s - V t s‖ ≤ M*η) :
    Cap U η a b (M+C) := by
  intro s hs t ht
  refine (norm_le_norm_sub_add (U t s) (V t s)).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add ((hw s hs t ht).trans ?_) (hv s hs t ht)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans
    (one_le_mul_of_one_le_of_one_le (edge_low he hu b t) (edge_low he hu a s))) hm.le

theorem Regular.bound (h : W.Regular f η) (hs : s ∈ Icc W.a W.b) (ht : t ∈ Icc W.a W.b)
    (hb : BlockCost n 2 K) (hc : ‖W.pairFlow f η t s‖ ≤ C) (hd : ‖W.restFlow f η t s‖ ≤ C) :
    ‖W.blockFlow f η t s‖ ≤ K*(C*K) := by
  have hp := hb.pos
  have hu := (norm_nonneg _).trans hc
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [h.split hs ht,mul_assoc,mul_assoc]
  apply (hb.fuse_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply max_le
  · exact ((W.pairFlow f η t s).le_of_opNorm_le hc _).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hb.gauge_le z)) hu)
  exact ((W.restFlow f η t s).le_of_opNorm_le hd _).trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hb.gauge_le z)) hu)

theorem Family.block_bound (h : W.Family F) : ∃ C > 0, ∀ᶠ q in approach,
    Cap (W.blockFlow (F q.1) q.2) q.2 W.a W.b C := by
  obtain ⟨K,hK⟩ := (block_cost n 2).exists
  obtain ⟨M,hM,hm⟩ := h.rest_bound
  obtain ⟨C,hC,hc⟩ := h.transfer
  have hp := hK.pos
  refine ⟨K*((C+M)*K),by positivity,?_⟩
  filter_upwards [hm,hc,h.regular,step_small] with q hl hc hi hu s hs t ht
  have he := hi.pos
  have ha := hc.bound.mono he hu (le_add_of_nonneg_right hM.le)
  have hb : ‖W.restFlow (F q.1) q.2 t s‖ ≤ (C+M)*edge q.2 W.b t*edge q.2 W.a s := by
    rw [mul_assoc]
    exact (hl s hs t ht).trans ((le_add_of_nonneg_left hC.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
        (edge_low he hu W.b t) (edge_low he hu W.a s))))
  exact (hi.bound hs ⟨hs.1.trans ht.1,ht.2⟩ hK (ha s hs t ht) hb).trans_eq (by ring)

end Window
end ReturnLaws
