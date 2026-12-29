module

public import Statement
public import Proofs.PhysicalImprove

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Removing the initial polynomial loss without a lower bound on the transmission -/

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

theorem iterate (hw : Arrangement (G.modelLimit k m J) ws) {d : ℕ} (hd : d ≤ k+k) :
    ∀ h > 0, ∃ M > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      ‖G.groupFlow J S v u‖ ≤ M * S.α^(k-1) * (S.e^d)⁻¹ := by
  induction hd using Nat.decreasingInduction with
  | self =>
    intro h hh
    obtain ⟨C,hC,hc⟩ := ((eventually_ge_atTop (1:ℝ)).and (hp.transit hw hh)).exists
    exact ⟨sectionCost g C ws,zero_lt_one.trans_le (sectionCost_large hC ws),
      hc.mono fun _ he u v hu => (he u v hu).start_bound⟩
  | of_succ d _ ih =>
    intro h hh
    obtain ⟨M,hM,hm⟩ := ih _ (half_pos hh)
    obtain ⟨C,hC,hc,hs⟩ := ((eventually_ge_atTop (1:ℝ)).and
      ((hp.transit hw hh).and (hp.short.sides J hh))).exists
    have h₁ := zero_lt_one.trans_le hC
    have h₂ := zero_lt_one.trans_le (productCap_large hC ws)
    have h₃ := direction_pos hC
    refine ⟨(1+C)*directionCost C*M + productCap C ws * (C*C),by positivity,?_⟩
    filter_upwards [hm,hc,hs] with e he hf hg u v hu
    exact (hf u v hu).improve (hg u v hu) (d := d) he

theorem complete_bound (hw : Arrangement (G.modelLimit k m J) ws) (hh : 0 < h) :
    ∃ M > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      ‖G.groupFlow J S v u‖ ≤ M * S.α^(k-1) := by
  simpa only [pow_zero,inv_one,mul_one] using hp.iterate hw (Nat.zero_le _) h hh

theorem complete_error (hw : Arrangement (G.modelLimit k m J) ws) (hh : 0 < h) :
    ∃ M > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      let S := chainScale k m e
      let X := G.groupFlow J S v u
      ‖X - mat X G.hi G.lo • G.groupLine u v‖ ≤ M * S.α^(k-1) * S.η := by
  obtain ⟨M,hM,hm⟩ := hp.complete_bound hw (half_pos hh)
  obtain ⟨C,hC,hc,hs⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hp.transit hw hh).and (hp.short.sides J hh))).exists
  have h₁ := zero_lt_one.trans_le hC
  have h₂ := direction_pos hC
  refine ⟨(1+C)*directionCost C*M,by positivity,?_⟩
  filter_upwards [hm,hc,hs] with e he hf hg u v hu
  have ht := (hf u v hu).tiny
  have ha := ht.pos
  apply ((hg u v hu).loss he).trans
  rw [show (1+C)*directionCost C * (chainScale k m e).e * (M * (chainScale k m e).α^(k-1)) =
    (1+C)*directionCost C*M * (chainScale k m e).α^(k-1) * (chainScale k m e).e by ring]
  exact mul_le_mul_of_nonneg_left ht.e_eta (by positivity)

end Powers

end Graded
end ReturnLaws
