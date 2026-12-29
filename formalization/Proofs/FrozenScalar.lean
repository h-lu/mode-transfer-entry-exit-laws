module

public import Statement
public import Proofs.Abscissa

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A forced scalar equation with a complex rate and uniform damping -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}

theorem max_slope {f : ℝ → ℝ} (hm : IsMaxOn f (Icc a b) t) (ha : a < t) (hb : t ≤ b)
    (hd : HasDerivWithinAt f d (Icc a b) t) : 0 ≤ d := by
  have hx : ∀ᶠ x in 𝓝[<] t, x ∈ Icc a b ∧ x < t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with x h₁ h₂
    exact ⟨⟨le_of_lt h₂,(le_of_lt h₁).trans hb⟩,h₁⟩
  have he : 𝓝[<] t ≤ 𝓝[Icc a b \ {t}] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hx.mono fun _ h => ⟨h.1,h.2.ne⟩))
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left he)
  filter_upwards [hx] with x hh
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hh.1)) (sub_nonpos.mpr hh.2.le)

theorem inner_rate (x z : ℂ) : ⟪x,z*x⟫ = z.re * ‖x‖^2 := by
  rw [Complex.inner,mul_assoc,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.normSq_eq_norm_sq,mul_zero,sub_zero]

theorem damped {y : ℝ → ℂ} {p : ℝ → ℝ} {r : ℝ → ℂ}
    (he : 0 < η) (hd : 0 < d) (hK : 0 ≤ K)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y
      ((1/η) • (z*y t - p t • y t + r t)) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, z.re + d ≤ p t)
    (hr : ∀ t ∈ Icc a b, ‖r t‖ ≤ d*K)
    (h₀ : ‖y a‖ ≤ K) (ht : t ∈ Icc a b) : ‖y t‖ ≤ K := by
  have hc : ContinuousOn (fun t => ‖y t‖^2) (Icc a b) :=
    fun t h => (hy t h).norm_sq.continuousWithinAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ht⟩ hc
  have huv := hm ht
  change ‖y t‖^2 ≤ ‖y u‖^2 at huv
  by_contra! h
  have h' : K < ‖y u‖ := by nlinarith [norm_nonneg (y u)]
  have hau : a < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact h'.not_ge h₀)
  have hs := max_slope hm hau hu.2 (hy u hu).norm_sq
  rw [real_inner_smul_right,inner_add_right,inner_sub_right,inner_rate,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at hs
  have hh := (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hs (by norm_num)) (one_div_pos.mpr he))
  have hi := (real_inner_le_norm (y u) (r u)).trans
    (mul_le_mul_of_nonneg_left (hr u hu) (norm_nonneg _))
  have hx := hK.trans_lt h'
  linarith only [hh,hi,mul_le_mul_of_nonneg_right (hp u hu) (sq_nonneg (‖y u‖)),
    mul_lt_mul_of_pos_left h' (mul_pos hd hx)]

end Frozen
end ReturnLaws
