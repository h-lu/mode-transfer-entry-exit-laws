module

public import Statement
public import Proofs.PhysicalUnframe
public import Proofs.GradeBounded

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Physical window maps with the exact prescribed polynomial exponent -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

namespace Powers
variable (hp : G.Powers k m J a b)
include hp

open Window

theorem controls (hw : Arrangement (G.modelLimit k m J) ws) (hj : 3*k+1 ≤ J)
    (hh : 0 < h) :
    ∃ B ≥ 1, ∃ L > 0, ∃ M > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      Valid g (G.A 0) (G.R 0) J u v e ∧ Evolves (G.A 0 e) e u v ∧
      G.GroupPass k J ws u v B L S ∧
      G.MapControl k J ws S u v M (G.V S (G.rate J S)) (G.Tstar 0 u v) := by
  obtain ⟨B,hB,L,hL,D,hD,hb⟩ := hp.with_bottom hw hh
  obtain ⟨C,hC,hc⟩ := ((eventually_gt_atTop (0:ℝ)).and (hp.short.order_data J)).exists
  have ht := sub_pos.mpr (hp.short.center.1.trans hp.short.center.2)
  have hd : 0 < truncCost D C a b := by unfold truncCost; positivity
  let M := truncCost D C a b + truncCost D C a b + D
  have hM : 0 < M := by unfold M; positivity
  refine ⟨B,hB,L,hL,3*C^2*M,by positivity,?_⟩
  filter_upwards [hb,hc,ScaleLimit.mul_small (D*C*(b-a)) (by norm_num : (0:ℝ)<1/2)]
    with e hu H he u v hv
  obtain ⟨hg,hk⟩ := hu u v hv H.valid
  have h₀ : G.OrderData J a b (chainScale k m e).e C := H
  have hs := h₀.absorb hp.short hv.sub (hv.lt hh).le hj hD hk he.le
  exact ⟨H.valid.restrict hv.sub,(evolves_of_continuous H.cont e).restrict hv.sub,
    hg,h₀.unframe hp.short hv.sub (hv.lt hh).le hM hs⟩

theorem window_map (hw : Arrangement (G.modelLimit k m J) ws) (hj : 3*k+1 ≤ J)
    (hh : 0 < h) (positiveB : Prop)
    (hB : Small fun e => ∀ u v, G.Ends a b h u v → ∀ p, G.Pieces J (chainScale k m e) ws u v p →
      positiveB → 0 < G.multiplier J (chainScale k m e) ws u v p) :
    ∃ b₁ > 0, ∃ b₂ > b₁, ∀ᶠ C : ℝ in atTop, Small fun e => ∀ u v, G.Ends a b h u v →
      G.WindowMap k J (chainScale k m e) ws positiveB u v (pairBound k (exponent k m))
        b₁ b₂ C := by
  obtain ⟨B,hb,L,_,M,_,hm⟩ := hp.controls hw hj hh
  have h₁ := zero_lt_one.trans_le hb
  have h₂ := inv_le_one_of_one_le₀ hb
  refine ⟨B⁻¹,inv_pos.mpr h₁,B+1,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop M] with C hc
  filter_upwards [hm,hB,ScaleLimit.pos] with e hu hp' he u v hv
  obtain ⟨hV,hE,hG,hT⟩ := hu u v hv
  have ha := hT.tiny.pos
  have hk := hT.tiny.eta_pos
  refine ⟨hV,hE,hG.lines,?_,hG.choice,?_⟩
  · intro s hs t ht
    rw [show (chainScale k m e).e = e from rfl,← window_cost_eq he hp.short.order m]
    exact (hT.pairs s hs t ht).trans (mul_le_mul_of_nonneg_right hc
      (zero_le_one.trans (hT.tiny.window_large _)))
  intro p hP
  have hf := hG.factor p hP
  exact ⟨hf.low,hf.high.trans (le_add_of_nonneg_right zero_le_one),hp' u v hv p hP,
    (hT.error p hP).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (pow_pos ha _).le) hk.le)⟩

end Powers

end Graded
end ReturnLaws
