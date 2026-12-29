module

public import Statement
public import Proofs.SignedTail
public import Proofs.SignedGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Truncation of the real action at fourth order -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

omit hc in
theorem cubic_remainder {f : ℝ → ℝ} (hf : Continuous f) (hR : 1 ≤ r)
    (hC : 0 < K) (ht : ∀ t : ℝ, r ≤ |t| → |f t| * |t|^3 ≤ K)
    (hl : u ≤ -r) (hr : r ≤ v) :
    |(∫ t in u..v, f t) - ∫ t, f t| ≤ 4*(K/r/r) := by
  have hp := zero_lt_one.trans_le hR
  have hb (t : ℝ) (hx : r ≤ |t|) : |f t| ≤ K/r/|t|^2 := by
    have hy := hp.trans_le hx
    rw [le_div_iff₀ (by positivity),le_div_iff₀ hp]
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |f t| *|t|^2)).trans
    simpa only [mul_assoc,← pow_succ] using ht t hx
  exact (Action.compare (C := 0) hR hl hr (div_pos hC hp).le (le_refl 0)
    hf.continuousOn hf (fun t _ hx => by simpa using hb t hx) hb
    (fun t _ => by simp) (by simp)).2

theorem fourth_tails (hk : k = 4) :
    ∃ R ≥ 1, ∃ C > 0, ∀ t : ℝ, R ≤ |t| →
      |G.gainRate k m (chainOrder k m) 0 t| * |t|^3 ≤ C := by
  obtain ⟨R,hR,C,hC,ht⟩ := hc.deviation_tail
  refine ⟨R,hR,C,hC,fun t hx => ?_⟩
  have hm := Complex.abs_re_le_norm (G.leading m t - ↑(G.envelope t))
  rw [Complex.sub_re,Complex.ofReal_re] at hm
  rw [hc.powers.origin,hc.pencil,hc.absc_eq]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ |t|^3)).trans ?_
  simpa only [show k-1=3 by omega] using ht t hx

theorem fourth_vanish (hn : G.corner m < 0) (hk : k = 4) :
    (∫ t, G.gainRate k m (chainOrder k m) 0 t) = 0 := by
  rw [hc.integrated_gain,rotation,ite_eq_left hn,show 2*Real.pi/(k:ℝ) = Real.pi/2 by
    rw [hk]; norm_num; ring,Real.cos_pi_div_two,mul_zero]

theorem fourth_integral (hn : G.corner m < 0) (hk : k = 4) (hh : 0 < h)
    (ha : h ≤ G.c-a) (hb : h ≤ b-G.c) :
    ∃ C > 0, ∃ q > 0, ∀ α ∈ Ioc 0 q,
      |∫ t in (a-G.c)/α..(b-G.c)/α, G.gainRate k m (chainOrder k m) 0 t| ≤ C*α^2 := by
  obtain ⟨R,hR,K,hK,ht⟩ := hc.fourth_tails hk
  have hp := zero_lt_one.trans_le hR
  refine ⟨4*K/h^2,by positivity,h/R,by positivity,fun α hα => ?_⟩
  have hu := hα.1
  have hr : R ≤ h/α := by
    rw [le_div_iff₀ hu,mul_comm]
    exact (le_div_iff₀ hp).mp hα.2
  have hl : (a-G.c)/α ≤ -(h/α) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha]) hu.le
  have hx := cubic_remainder hc.powers.origin_cont (hR.trans hr) hK
    (fun t hy => ht t (hr.trans hy)) hl (div_le_div_of_nonneg_right hb hu.le)
  rw [hc.fourth_vanish hn hk,sub_zero] at hx
  exact hx.trans_eq (by field_simp)

end Chain

end Graded
end ReturnLaws
