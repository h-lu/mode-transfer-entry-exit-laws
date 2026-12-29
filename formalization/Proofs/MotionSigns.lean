module

public import Statement
public import Proofs.MotionRead

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The signs of the three nonzero real actions -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

theorem displacement_margin (H L : ℝ) (ht : 0 < tol) :
    ∃ V > 0, V ≤ tol ∧ (0 < H/L → V < H/L) ∧ (H/L < 0 → V < -(H/L)) := by
  by_cases hh : H/L = 0
  · exact ⟨tol,ht,le_rfl,by simp [hh],by simp [hh]⟩
  refine ⟨min tol (|H/L|/2),lt_min ht (half_pos (abs_pos.mpr hh)),min_le_left ..,?_,?_⟩
  · intro hp
    exact lt_of_le_of_lt (min_le_right ..) (by rw [abs_of_pos hp]; linarith)
  intro hn
  exact lt_of_le_of_lt (min_le_right ..) (by rw [abs_of_neg hn]; linarith)

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem gain_pos (hp : 0 < G.corner m) : 0 < G.realGain m := by
  simpa [realGain,rotation,hp.not_gt] using hc.j_pos

theorem gain_three (hn : G.corner m < 0) (hk : k = 3) : G.realGain m < 0 := by
  rw [realGain,rotation,ite_eq_left hn,show (k:ℝ) = 3 by exact_mod_cast hk]
  exact mul_neg_of_pos_of_neg hc.j_pos (Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

theorem gain_large (hn : G.corner m < 0) (hk : 5 ≤ k) : 0 < G.realGain m := by
  rw [realGain,rotation,ite_eq_left hn]
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by positivity
  have := Real.pi_pos
  refine mul_pos hc.j_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos (mul_pos two_pos this) hp],?_⟩)
  rw [div_lt_iff₀ hp]
  nlinarith

theorem motion_signs (hl : 0 < L) (hα : 0 < α)
    (hu : 0 < G.realGain m/L → ε < G.realGain m/L)
    (hv : G.realGain m/L < 0 → ε < -(G.realGain m/L))
    (hx : |x - y + G.realGain m/L * α^2| ≤ ε*α^2) :
    (0 < G.corner m → x < y) ∧
    (G.corner m < 0 → k = 3 → y < x) ∧ (G.corner m < 0 → 5 ≤ k → x < y) := by
  have hh := pow_pos hα 2
  have hs (hp : 0 < G.realGain m) : x < y := by
    linarith only [(abs_le.mp hx).2,mul_lt_mul_of_pos_right (hu (div_pos hp hl)) hh]
  refine ⟨fun hp => hs (hc.gain_pos hp),?_,fun hn hk => hs (hc.gain_large hn hk)⟩
  intro hn hk
  have hg := hv (div_neg_of_neg_of_pos (hc.gain_three hn hk) hl)
  linarith only [(abs_le.mp hx).1,mul_lt_mul_of_pos_right hg hh]

end Chain

end Graded
end ReturnLaws
