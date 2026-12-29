module

public import Statement
public import Proofs.SignedNorm
public import Proofs.SignedActual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Relative statements on arbitrary sparse sets away from a zero -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Window
variable {ws : List (Window k)} {W : Window k} {C : ℝ} {P : ℝ → Line k}
local notation "F" => G.current k m (chainOrder k m)

omit hc in
theorem value_lower {B D L : ℝ} {Z : Vec n}
    (ha : 0 < α) (hM : 0 < M) (hβ : 0 < β) (hb : L ≤ |B|)
    (hr : β ≤ |G.row 0 u Z|) (hv : M⁻¹ ≤ ‖G.column 0 v‖) :
    (M⁻¹*(L*β)) * α * |D| ≤ ‖(α*B*D) • G.Tstar 0 u v Z‖ := by
  rw [Tstar,outer,ContinuousLinearMap.smulRight_apply,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos ha]
  have hm := (inv_pos.mpr hM).le
  rw [show M⁻¹*(L*β)*α*|D| = α*L*|D| *(β*M⁻¹) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha.le)
    (abs_nonneg _)) (mul_le_mul hr hv hm (abs_nonneg _)) (mul_nonneg hβ.le hm) (by positivity)

theorem relative (hw : G.Choice m ws) (hh : 0 < h) (hβ : 0 < β) :
    ∃ C > 0, ∀ E, G.Away m ws E → Small fun e => e ∈ E →
      ∀ u v, G.Ends a b h u v → G.Relative m ws e u v β C := by
  obtain ⟨M,hM,hv⟩ := hc.bounded_sections hh
  obtain ⟨L,hL,U,_,K,hK,hk⟩ := hc.actual hw hh
  have hd := mul_pos (inv_pos.mpr hM) (mul_pos hL hβ)
  refine ⟨K/(M⁻¹*(L*β)),div_pos hK hd,?_⟩
  intro E hE
  filter_upwards [ScaleLimit.pos,hk,hE 1 one_pos] with e he ht hr hmem u v hu
  let S := chainScale k m e
  let J := chainOrder k m
  let D := G.oscillation m ws e
  have hD : D ≠ 0 := (hr hmem).1
  have ha : 0 < S.α := Real.rpow_pos_of_pos he _
  have hp := (ht _ _ hu).2.2.2.2.2
  have hv' := (hv u v hu).2.2.2.2.1
  let V := G.V S (G.rate J S)
  intro P hP Z hZ hz
  let B := G.multiplier J S ws u v P
  have hv₀ : L ≤ |B| := (hp P hP).1
  have he₀ : G.Absolute k J S u v (B*D) K := (hp P hP).2.2.2
  apply relative_norm hD hd (pow_pos ha (k-1)) hK (value_lower (pow_pos ha _) hM hβ hv₀ hz hv')
  have hf := (V v u - (S.α^(k-1)*(B*D)) • G.Tstar 0 u v).le_of_opNorm_le he₀ Z
  rw [sub_apply,smul_apply,← mul_assoc,hZ,mul_one] at hf
  exact hf

end Chain

end Graded
end ReturnLaws
