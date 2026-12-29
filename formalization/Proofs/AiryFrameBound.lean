module

public import Statement
public import Proofs.AiryNormalize
public import Proofs.AiryMass
public import Proofs.AiryBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A common envelope for the two normalized states -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

def c₀ := (column_bounds (show 0 ≤ 1 by decide)).choose
def c₁ := (column_bounds (show 1 ≤ 1 by decide)).choose

theorem c₀_pos : 0 < c₀ := (column_bounds (show 0 ≤ 1 by decide)).choose_spec.1
theorem c₁_pos : 0 < c₁ := (column_bounds (show 1 ≤ 1 by decide)).choose_spec.1

def frameCost (M : ℝ) := M*(c₀*M) + (M*(c₀*M) + M*(c₁*(M*M+1)*(M+1)))

theorem frameCost_pos (hm : 0 < M) : 0 < frameCost M := by
  have h₀ := c₀_pos
  have h₁ := c₁_pos
  unfold frameCost
  positivity

namespace Control
variable {Y : ℕ → ℝ → ℝ → ℝ} (hc : S.Control i M)
include hc

theorem pos : 0 < M := lt_of_lt_of_le zero_lt_one hc.large

theorem coeff (hx : x ∈ S.span i) : |S.σ / S.pref i x| ≤ M := by
  rw [abs_div,S.abs_sign,abs_of_pos (pref_pos hx),div_le_iff₀ (pref_pos hx)]
  exact hc.floor x hx

theorem column0 (hy : Y = colA ∨ Y = colB) (hh : 0 < h) (hx : x ∈ S.span i) :
    |Y 0 h (S.zeta i x)| ≤ c₀*M*envelope i.Q h x := by
  have he := (column_bounds (show 0 ≤ 1 by decide)).choose_spec.2 h hh (S.zeta i x)
  have hv : |Y 0 h (S.zeta i x)| ≤ c₀ * amp 0 (fourth (S.zeta i x)+h) := by
    rcases hy with rfl|rfl
    · exact he.1
    · exact he.2
  apply hv.trans
  rw [amp_zero,mul_assoc c₀]
  apply mul_le_mul_of_nonneg_left _ c₀_pos.le
  have ht := add_pos_of_nonneg_of_pos (fourth_nonneg (S.zeta i x)) hh
  have hr := add_pos_of_nonneg_of_pos (fourth_nonneg (i.Q x)) hh
  rw [envelope,← div_eq_mul_inv,← one_div,div_le_div_iff₀ ht hr,one_mul,fourth_zeta hx]
  calc
    _ ≤ M*S.pref i x * fourth (i.Q x) + M*h := add_le_add
      (le_mul_of_one_le_left (fourth_nonneg _) (hc.floor x hx))
      (le_mul_of_one_le_left hh.le hc.large)
    _ = _ := by ring

theorem column1 (hy : Y = colA ∨ Y = colB) (hh : 0 < h) (hu : h ≤ 1) (hx : x ∈ S.span i) :
    |Y 1 h (S.zeta i x)| ≤ c₁*(M*M+1)*(M+1)*envelope i.Q h x := by
  have he := (column_bounds (show 1 ≤ 1 by decide)).choose_spec.2 h hh (S.zeta i x)
  have hv : |Y 1 h (S.zeta i x)| ≤ c₁ * amp 1 (fourth (S.zeta i x)+h) := by
    rcases hy with rfl|rfl
    · exact he.1
    · exact he.2
  have hm := hc.pos
  have hp := c₁_pos
  have hn := fourth_nonneg (i.Q x)
  apply hv.trans
  rw [amp_one (add_pos_of_nonneg_of_pos (fourth_nonneg _) hh),fourth_zeta hx,
    envelope,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  gcongr
  · exact hc.cap x hx
  · exact hc.q x hx
  · exact hc.q x hx

theorem frame (hy : Y = colA ∨ Y = colB) (hh : 0 < h) (hu : h ≤ 1) (hx : x ∈ S.span i) :
    ‖S.frameCol i h Y x‖ ≤ frameCost M*envelope i.Q h x := by
  have hm := hc.pos
  have hp := c₀_pos
  have hv := envelope_pos i.Q hh x
  have h0 := hc.column0 hy hh hx
  have h1 := hc.column1 hy hh hu hx
  unfold frameCol
  apply (planeVec_bound _ _).trans
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_mul,abs_of_pos (pref_pos hx),abs_mul,abs_mul,abs_of_pos (pow_pos hh _),abs_mul]
  calc
    _ ≤ M * (c₀*M*envelope i.Q h x) +
        (M * (c₀*M*envelope i.Q h x) + M * (c₁*(M*M+1)*(M+1)*envelope i.Q h x)) := by
      have hs : h^6 * |S.data.d i x| ≤ M := (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ hh.le hu)).trans (hc.slope x hx)
      gcongr
      · exact hc.cap x hx
      · exact hc.coeff hx
    _ = _ := by unfold frameCost; ring
end Control

end Side

end Airy
end ReturnLaws
