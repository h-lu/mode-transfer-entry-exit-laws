module

public import Statement
public import Proofs.TripleEnergy
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Entrance on the given physical sphere -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

def colK (B : Op 3) := 1 + 2 * ‖B‖ * L B * (1 + ‖B‖)

theorem colK_ge (B : Op 3) : 1 ≤ colK B := by
  have := L_pos B
  exact le_add_of_nonneg_right (by positivity)

theorem colK_pos (B : Op 3) : 0 < colK B := one_pos.trans_le (colK_ge _)

structure Regime (B : Op 3) (e : ℝ) : Prop where
  pos : 0 < e
  narrow : colK B * e ≤ 1/128
  weak : e * ‖B‖ ≤ 0.001
  small : 2 * L B * Real.exp (-0.004/e) ≤ e

theorem regime (B : Op 3) : Small (Regime B) := by
  filter_upwards [ScaleLimit.pos,
    ScaleLimit.mul_small (colK B) (by norm_num : (0:ℝ) < 1/128),
    ScaleLimit.mul_small ‖B‖ (by norm_num : (0:ℝ) < 0.001),
    ScaleLimit.linear (by norm_num : (0:ℝ) < 0.004) (2*L B)] with e he h₁ h₂ h₃
  exact ⟨he,h₁.le,by rw [mul_comm]; exact h₂.le,h₃⟩

theorem Regime.e_le (r : Regime B e) : e ≤ colK B * e :=
  le_mul_of_one_le_left r.pos.le (colK_ge _)

theorem Regime.e_small (r : Regime B e) : e ≤ 1/128 := r.e_le.trans r.narrow

theorem Regime.decrease (r : Regime B e) (hδ : 0 < δ) (hd : |d| ≤ 1/4) :
    StrictAntiOn (fun x => ‖y B δ e d x‖) (Icc (-2) (-1.5)) := by
  have he := r.pos
  have hsq : StrictAntiOn (fun x => ‖y B δ e d x‖^2) (Icc (-2) (-1.5)) := by
    apply strictAnti_of_slope
    intro x hx
    refine ⟨_,(y_deriv B δ e d x).norm_sq.hasDerivWithinAt,?_⟩
    rw [real_inner_smul_right,← energy]
    apply mul_neg_of_pos_of_neg (by norm_num)
    apply mul_neg_of_pos_of_neg (by positivity)
    apply lt_of_le_of_lt (energy_le B d x he _)
    rw [top_left (by linarith [hx.2,max_small hd])]
    exact mul_neg_of_neg_of_pos (by linarith [r.weak])
      (sq_pos_of_pos (norm_pos_iff.mpr (y_ne B hδ e d hx.1)))
  intro x hx t ht hxt
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hsq hx ht hxt)

theorem Regime.before (r : Regime B e) (hδ : 0 < δ) (hd : |d| ≤ 1/4) :
    Enters (y B δ e d) (-2) δ ∧ Inside (y B δ e d) δ (-2) u := by
  have h₀ : ‖y B δ e d (-2)‖ = δ := by
    rw [y_start,norm_smul,Real.norm_eq_abs,abs_of_pos hδ,input_norm,mul_one]
  have hs := r.decrease hδ hd
  refine ⟨⟨h₀,-1.5,by norm_num,hs⟩,?_⟩
  intro x hx
  rcases le_total x (-1.5) with ht|ht
  · exact (hs (left_mem_Icc.mpr (by norm_num)) ⟨hx.1.le,ht⟩ hx.1).trans_eq h₀
  have hv : x ≤ 0.64 := hx.2.trans (by norm_num [u])
  apply (y_bound B hδ _ r.pos ⟨hx.1.le,hv⟩).trans_lt
  rw [mul_assoc]
  apply mul_lt_of_lt_one_right hδ
  have h₁ : Real.exp (S d x/e) ≤ Real.exp (-0.004/e) := by
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith [S_pre hd ⟨ht,hx.2⟩]) r.pos.le
  linarith only [mul_le_mul_of_nonneg_left h₁ (L_pos B).le,r.small,r.e_small]

end Triple
end ReturnLaws
