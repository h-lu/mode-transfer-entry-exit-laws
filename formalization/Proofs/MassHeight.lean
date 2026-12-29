module

public import Statement
public import Proofs.MassTailLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Equivalent compact ranges of the height and the mass -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def height (S : Shot s) (e : ℝ) := e^(S.power/(S.D.n:ℝ))
def factor (S : Shot s) := (S.D.p:ℝ)*S.D.c*S.δ^S.D.p
theorem height_pos (S : Shot s) (he : 0 < e) : 0 < S.height e := Real.rpow_pos_of_pos he _

theorem compare_powers {p : ℕ} (hp : 0 < p) (hk : 0 < K) (hl : 1 ≤ L) :
    ∃ C > 0, ∀ d > 0, ∀ t > 0,
      (Comparable L (K*(d/t)^p) 1 → Comparable C d t) ∧
      (Comparable L d t → Comparable C (K*(d/t)^p) 1) := by
  let C := max 1 (max (L*K) (max (L/K) (max (K*L^p) (L^p/K))))
  have hh : 1 ≤ C ∧ L*K ≤ C ∧ L/K ≤ C ∧ K*L^p ≤ C ∧ L^p/K ≤ C := by
    simp [C,le_max_iff]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hh
  have hc := zero_lt_one.trans_le h₀
  have hL := zero_lt_one.trans_le hl
  have h₅ := le_self_pow₀ h₀ hp.ne'
  refine ⟨C,hc,?_⟩
  intro d hd t ht
  have hx := div_pos hd ht
  constructor
  · intro h
    refine ⟨ht,?_,?_⟩
    · have h₆ : 1 ≤ C*(d/t) := by
        apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
        rw [one_pow,mul_pow]
        exact (h.2.1.trans_eq (mul_assoc _ _ _).symm).trans
          (mul_le_mul_of_nonneg_right (h₁.trans h₅) (pow_pos hx _).le)
      rwa [← mul_div_assoc,one_le_div ht] at h₆
    apply (div_le_iff₀ ht).mp
    apply le_of_pow_le_pow_left₀ hp.ne' hc.le
    apply le_trans _ (h₂.trans h₅)
    rw [le_div_iff₀ hk,mul_comm]
    exact h.2.2.trans_eq (mul_one _)
  intro h
  refine ⟨one_pos,?_,?_⟩
  · have h₆ : 1 ≤ L*(d/t) := by rw [← mul_div_assoc,one_le_div ht]; exact h.2.1
    have h₇ := pow_le_pow_left₀ zero_le_one h₆ p
    rw [one_pow,mul_pow] at h₇
    rw [← mul_assoc]
    exact h₇.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp h₄) (by positivity))
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le
    ((div_le_iff₀ ht).mpr h.2.2) _) hk.le).trans h₃

namespace Stage
variable (h : S.Stage)
include h

theorem power_pos : 0 < S.power :=
  div_pos (sub_pos.mpr (by linarith only [h.n_large])) h.p_cast

theorem factor_pos (hc : 0 < S.D.c) : 0 < S.factor :=
  mul_pos (mul_pos h.p_cast hc) (pow_pos h.pos _)

theorem w_pow (he : 0 < e) : S.w e ^ S.D.n = e := by
  rw [w,← Real.rpow_mul_natCast he.le,one_div,inv_mul_cancel₀ h.n_cast.ne',Real.rpow_one]

theorem height_pow (he : 0 < e) : S.height e ^ S.D.p = e ^ (1 - 1/(S.D.n:ℝ)) := by
  rw [height,power,← Real.rpow_mul_natCast he.le]
  congr 1
  have := h.p_cast
  have := h.n_cast
  field_simp


theorem G_height (he : 0 < e) (d : ℝ) : S.G e d = S.factor * (d / S.height e)^S.D.p := by
  rw [G,div_pow,h.height_pow he,Real.rpow_sub he,Real.rpow_one,factor,w]
  rw [div_div_eq_mul_div]
  ring

theorem height_scale (hc : 0 < S.D.c) : S.HeightScale := by
  intro L hL
  obtain ⟨C,hC,hh⟩ := compare_powers h.p_pos (h.factor_pos hc) hL
  refine ⟨C,hC,?_⟩
  filter_upwards [ScaleLimit.pos] with e he
  intro d hd
  rw [h.G_height he]
  exact hh d hd _ (S.height_pos he)

theorem mass_data (hc : 0 < S.D.c) : S.MassData :=
  ⟨h.height_scale hc,fun z => ⟨h.partial_integrable z,h.J_pos z⟩,h.J_mono,h.integrable_iff,
    fun hn => ⟨h.Jinf_pos hn,h.J_limit hn⟩,h.J_odd⟩

end Stage
end Shot
end ReturnLaws
