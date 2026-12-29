module

public import Statement
public import Proofs.TerminalParts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform size of the forcing terms after projection and normalization -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

variable {f : ℝ → Vec n} {B : ℝ → Op n}

namespace EndFrame
variable (h : P.EndFrame γ e M)

def fee (M e N : ℝ) := N + M*(e+N) + e*M*M

def loss (M γ e N : ℝ) := fee M e N/γ + M * fee M e N/(γ/2)

theorem fee_nonneg (hm : 0 < M) (he : 0 < e) (hn : 0 ≤ N) : 0 ≤ fee M e N := by
  unfold fee; positivity

theorem loss_small (M γ : ℝ) {z : ℝ → ℝ} (hz : Tendsto z (𝓝[>] 0) (𝓝 0))
    (hη : 0 < η) : Small fun e => loss M γ e (z e) < η := by
  have hh := ScaleLimit.id_zero
  have ht := (hz.add ((hh.add hz).const_mul M)).add ((hh.mul_const M).mul_const M)
  have hv := (ht.div_const γ).add ((ht.const_mul M).div_const (γ/2))
  simp only [mul_zero,zero_mul,zero_add,zero_div] at hv
  exact hv.eventually_lt_const hη

include h

theorem pos : 0 < M := one_pos.trans_le h.size

theorem row_size (ht : t ∈ Icc P.u P.v) (y : Vec n) :
    |P.l t y| ≤ M*‖y‖ := (P.l t).le_of_opNorm_le (h.rows _ ht).1 _

theorem row_error (ht : t ∈ Icc P.u P.v)
    (hy : ‖P.profile e χ Y t‖ ≤ U) (hf : ‖P.profile e χ f t‖ ≤ N*U) :
    P.inverseWeight e χ t * |P.rowError e Y f t| ≤ M*(e+N)*U := by
  let w := P.inverseWeight e χ t
  have hw : 0 < w := P.inverse_pos ..
  have hd := (deriv P.l t).le_of_opNorm_le (h.rows _ ht).2.2 (Y t)
  rw [Real.norm_eq_abs] at hd
  have he := h.step.1
  have hm := h.pos
  rw [profile_norm] at hy hf
  rw [rowError]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le).trans
  rw [abs_mul,abs_of_pos he]
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hd he.le)
    (h.row_size ht _)) hw.le).trans
  change w*‖Y t‖ ≤ U at hy
  change w*‖f t‖ ≤ N*U at hf
  linarith only [mul_le_mul_of_nonneg_left hy (mul_pos hm he).le,
    mul_le_mul_of_nonneg_left hf hm.le]

theorem col_error (ht : t ∈ Icc P.u P.v)
    (hy : ‖P.profile e χ Y t‖ ≤ U) (hf : ‖P.profile e χ f t‖ ≤ N*U) :
    ‖P.profile e χ (P.colError e Y f) t‖ ≤ fee M e N * U := by
  let w := P.inverseWeight e χ t
  have hw : 0 < w := P.inverse_pos ..
  have he := h.step.1
  have hm := h.pos
  have hr := h.row_error ht hy hf
  have hh := mul_le_mul (h.row_size ht (Y t)) (h.rows _ ht).2.1 (norm_nonneg _)
    (mul_nonneg hm.le (norm_nonneg _))
  rw [profile_norm,colError]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) hw.le).trans
  rw [norm_smul,norm_smul,(h.side.spectral ht).2.2,mul_one,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_of_pos he]
  rw [profile_norm] at hy hf
  unfold fee w at *
  linarith only [hr,hf,mul_le_mul_of_nonneg_left hh (mul_pos hw he).le,
    mul_le_mul_of_nonneg_left hy (mul_pos (mul_pos he hm) hm).le]

theorem row_le (ht : t ∈ Icc P.u P.v) (hn : 0 ≤ N)
    (hy : ‖P.profile e χ Y t‖ ≤ U) (hf : ‖P.profile e χ f t‖ ≤ N*U) :
    |P.inverseWeight e χ t * P.rowError e Y f t| ≤ fee M e N * U := by
  rw [abs_mul,abs_of_pos (P.inverse_pos ..)]
  have := h.step.1
  have := h.pos
  exact (h.row_error ht hy hf).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left hn).trans (le_add_of_nonneg_right (by positivity)))
    ((norm_nonneg _).trans hy))

theorem loss_bound (hn : 0 ≤ N) :
    0 ≤ fee M e N/γ ∧ 0 ≤ M * fee M e N/(γ/2) := by
  have := h.gap
  have hm := h.pos
  have hf := fee_nonneg hm h.step.1 hn
  constructor <;> positivity

end EndFrame
end Passage
end ReturnLaws
