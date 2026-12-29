module

public import Statement
public import Proofs.SignedActual
public import Proofs.SignedNorm
public import Proofs.PhysicalComparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The signed cut tested against its fixed exterior lines -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

def response (G : Graded n k 0) (m : ℕ) (a b e : ℝ) : ℝ :=
  let S := chainScale k m e
  G.test 0 a b (G.V S (G.rate (chainOrder k m) S) b a) / S.α^(k-1)

namespace Chain

theorem test_error {V T : Op n} {C : ℝ} (hM : 0 < M)
    (hr : ‖G.row 0 b‖ ≤ M) (hl : ‖G.column 0 a‖ ≤ M)
    (ht : G.test 0 a b T = 1) (hp : 0 < p) (he : ‖V - (p*x) • T‖ ≤ C*p*η) :
    |G.test 0 a b V / p - x| ≤ (M^2*C)*η := by
  have hb := ((G.row 0 b).le_of_opNorm_le hr ((V - (p*x) • T) (G.column 0 a))).trans
    (mul_le_mul_of_nonneg_left (((V - (p*x) • T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) hM.le)
  rw [sub_apply,smul_apply,map_sub,map_smul,
    smul_eq_mul,Real.norm_eq_abs] at hb
  unfold test at ht ⊢
  rw [ht,mul_one] at hb
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hM.le) hM.le).trans_eq
    (by ring))

variable (hc : G.Chain m a b)
include hc

theorem response_law {ws : List (Window k)} (hw : G.Choice m ws) :
    ∃ l > 0, ∃ r > l, ∃ C > 0, Small fun e => ∃ B ∈ Icc l r,
      |G.response m a b e - B * G.oscillation m ws e| ≤ C * (chainScale k m e).η := by
  obtain ⟨hh,ha⟩ := hc.short.fixed_margin
  obtain ⟨M,hM,hb⟩ := hc.bounded_sections hh
  obtain ⟨_,hr,hl,_,_,ht⟩ := hb _ _ ha
  obtain ⟨l,h₁,r,h₂,C,hC,hw'⟩ := hc.actual hw hh
  refine ⟨l,h₁,r,h₂,M^2*C,by positivity,?_⟩
  filter_upwards [hw',ScaleLimit.pos] with e he hp
  obtain ⟨_,_,_,_,⟨P,hP⟩,hg⟩ := he _ _ ha
  let S := chainScale k m e
  let B := G.multiplier (chainOrder k m) S ws a b P
  obtain ⟨hlow,hup,hs,hd⟩ := hg _ hP
  rw [abs_of_pos (hs trivial)] at hlow hup
  have hα : 0 < S.α := Real.rpow_pos_of_pos hp _
  exact ⟨B,⟨hlow,hup⟩,test_error hM hr hl ht (pow_pos hα _) hd⟩

end Chain

end Graded
end ReturnLaws
