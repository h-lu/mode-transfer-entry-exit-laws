module

public import Statement
public import Proofs.MotionCut
public import Proofs.SignedAway

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The logarithmic cost of finite incidence and chain scaling -/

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

open Window

def timeCoeff (k m j : ℕ) : ℝ := j + exponent k m * (↑(k-1 : ℕ) : ℝ)

theorem price_ne (k m j : ℕ) (he : 0 < e) (hD : D ≠ 0) :
    chainPrice k m j e D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_pos he _).ne' (pow_pos (Real.rpow_pos_of_pos he _) _).ne') hD

theorem price_log (k m j : ℕ) (he : 0 < e) (hD : Factor D K) :
    |costReal e (chainPrice k m j e D) - timeCoeff k m j * e * logScale e| ≤ K*e := by
  have ha := Real.rpow_pos_of_pos he (exponent k m)
  have hv : abs (Real.log |D|) ≤ K := by
    refine abs_le.mpr ⟨neg_le.mp ?_,(Real.log_le_self (abs_nonneg _)).trans hD.high⟩
    rw [← Real.log_inv,← abs_inv]
    exact (Real.log_le_self (abs_nonneg _)).trans hD.back
  have hh := mul_le_mul_of_nonneg_right hv he.le
  simp only [costReal,chainPrice,chainScale,abs_mul,
    abs_of_pos (pow_pos he _),abs_of_pos (pow_pos ha _)]
  rw [Real.log_mul (mul_pos (pow_pos he _) (pow_pos ha _)).ne' (abs_ne_zero.mpr hD.ne),
    Real.log_mul (pow_pos he _).ne' (pow_pos ha _).ne',Real.log_pow,Real.log_pow,Real.log_rpow he,
    logScale_eq,timeCoeff]
  convert hh using 1
  rw [← abs_of_pos he,← abs_mul,abs_of_pos he,← abs_neg (Real.log |D| * e)]
  congr 1
  ring

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem vanishing_space : Tendsto (fun e => (chainScale k m e).α) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < exponent k m := by
    have := hc.powers.start
    have := G.dim_pos
    unfold exponent
    positivity
  have hv := (Real.continuous_rpow_const hp.le).tendsto 0
  rw [Real.zero_rpow hp.ne'] at hv
  exact hv.mono_left nhdsWithin_le_nhds

theorem vanishing_log :
    Tendsto (fun e => (chainScale k m e).η * logScale e) (𝓝[>] 0) (𝓝 0) := by
  have hk : (0:ℝ) < k := by exact_mod_cast G.dim_pos
  have hs : (2:ℝ)*m < k := by exact_mod_cast hc.powers.slow
  have hp : 0 < 1 - exponent k m * (↑(2:ℕ) : ℝ) := by
    rw [exponent,div_mul_eq_mul_div,sub_pos,div_lt_iff₀ hk]
    norm_num
    linarith
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero hp).neg
  rw [neg_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ScaleLimit.pos] with e he
  simp only [logScale_eq,Scale.η,chainScale,Real.rpow_sub he,Real.rpow_one,
    Real.rpow_mul_natCast he.le,mul_neg]
  ring

theorem cheap_price (j : ℕ) (K : ℝ) (ht : 0 < tol) :
    Small fun e => ∀ D, Factor D K →
      |costReal e (chainPrice k m j e D)| ≤ tol*(chainScale k m e).α^2 := by
  have hh := ((hc.speed_limit.mono_right nhdsWithin_le_nhds).const_mul K).add
    ((hc.vanishing_log.const_mul (timeCoeff k m j)).abs)
  simp only [mul_zero,abs_zero,add_zero] at hh
  filter_upwards [ScaleLimit.pos,hh.eventually (gt_mem_nhds ht)] with e he hh D hD
  have ha : 0 < (chainScale k m e).α := Real.rpow_pos_of_pos he _
  have hu := mul_le_mul_of_nonneg_right hh.le (sq_nonneg (chainScale k m e).α)
  have hs : (chainScale k m e).η * (chainScale k m e).α^2 = e :=
    div_mul_cancel₀ _ (pow_pos ha _).ne'
  rw [add_mul,mul_assoc,hs,← abs_of_nonneg (sq_nonneg (chainScale k m e).α),← abs_mul,abs_of_nonneg (sq_nonneg (chainScale k m e).α),
    mul_assoc, mul_assoc (chainScale k m e).η, mul_comm (logScale e), ← mul_assoc (chainScale k m e).η,hs,← mul_assoc] at hu
  have hv := abs_sub_abs_le_abs_sub (costReal e (chainPrice k m j e D))
    (timeCoeff k m j*e*logScale e)
  exact (sub_le_iff_le_add.mp (hv.trans (price_log k m j he hD))).trans hu

end Chain

end Graded
end ReturnLaws
