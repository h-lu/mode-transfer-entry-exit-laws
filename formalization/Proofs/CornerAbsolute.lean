module

public import Statement
public import Proofs.CornerCompare
public import Proofs.SignedActual
public import Proofs.SignedNorm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform absolute replacement in the original physical coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

theorem replace_absolute {J : ℕ} {S : Scale 0} {C L : ℝ}
    (ha : 0 < S.α) (hs : G.Absolute k J S u v x C)
    (he : |x-y| ≤ K*S.η) (ht : ‖G.Tstar 0 u v‖ ≤ L) :
    G.Absolute k J S u v y (C + K*L) := by
  have hp := pow_pos ha (k-1)
  have hd : ‖(S.α^(k-1) * x) • G.Tstar 0 u v - (S.α^(k-1) * y) • G.Tstar 0 u v‖ ≤
      S.α^(k-1) * (K*S.η) * L := by
    rw [← sub_smul (S.α^(k-1) * x) (S.α^(k-1) * y) (G.Tstar 0 u v),← mul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    have hb := mul_le_mul_of_nonneg_left he hp.le
    exact mul_le_mul hb ht (norm_nonneg _) ((mul_nonneg hp.le (abs_nonneg _)).trans hb)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hs hd)).trans_eq (by ring)

theorem Chain.constant_phase (hc : G.Chain m a b) (hf : G.Homogeneous m a b) (hh : 0 < h) :
    ∃ C > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      G.Absolute k (chainOrder k m) (chainScale k m e) u v (G.homogeneousValue m e) C := by
  obtain ⟨ws,hw,K,hK,he⟩ := hc.constant_estimate hh hf
  obtain ⟨M,hM,hm⟩ := hc.bounded_sections hh
  obtain ⟨_,_,_,_,C,hC,ha⟩ := hc.actual hw hh
  refine ⟨C + K*(M*M),by positivity,?_⟩
  filter_upwards [ha,he,hc.power_error] with e hs hd hα u v hu
  obtain ⟨_,_,_,_,⟨P,hP⟩,hp⟩ := hs u v hu
  obtain ⟨_,_,hB,hA⟩ := hp P hP
  obtain ⟨hl,_,_,hr,_⟩ := hm u v hu
  have ht : ‖G.Tstar 0 u v‖ ≤ M*M :=
    (Window.outer_bound _ _).trans (mul_le_mul hr hl (norm_nonneg _) hM.le)
  exact replace_absolute hα.1 hA (hd u v hu P hP (hB trivial)) ht

end Graded
end ReturnLaws
