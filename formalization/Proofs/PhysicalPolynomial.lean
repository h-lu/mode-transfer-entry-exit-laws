module

public import Statement
public import Proofs.PhysicalControlMap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Reinsertion of the complementary block, including zero-dimensional complements -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

theorem GroupPass.polynomial (H : G.GroupPass k J ws u v B M S)
    (hs : G.Short k a b) (hh : 0 < h) (he : G.Ends a b h u v)
    (hv : Valid g (G.A 0) (G.R 0) J a b S.e)
    (hd : BlockCost n g C) (hK : 0 < K)
    (hb : OnPairs a b fun s t => ‖G.bottomFlow J S.e t s‖ ≤ K)
    (hf : ‖G.bottomFlow J S.e v u‖ ≤ S.e^(k+1)) :
    G.MapControl k J ws S u v (C^2*K+C^2+C^2*M) (G.blockFlow J S.e) (G.transferLine u v) := by
  apply (H.pad hd).add_error (by positivity) (sq_nonneg _)
  · intro s hs' t ht'
    have ht : t ∈ Icc u v := ⟨hs'.1.trans ht'.1,ht'.2⟩
    rw [hs.block_split (S := S) hv (he.sub hs') (he.sub ht),paddedFlow,add_sub_cancel_left]
    exact hd.bottom (hb s (he.sub hs') t ⟨ht'.1,(he.sub ht).2⟩)
  have hu := he.sub (left_mem_Icc.mpr (he.lt hh).le)
  have hw := he.sub (right_mem_Icc.mpr (he.lt hh).le)
  rw [hs.block_split (S := S) hv hu hw,paddedFlow,add_sub_cancel_left,mul_assoc]
  exact hd.bottom (hf.trans (H.tiny.power_error k))

theorem Powers.with_bottom (hp : G.Powers k m J a b)
    (hw : Arrangement (G.modelLimit k m J) ws) (hh : 0 < h) :
    ∃ B ≥ 1, ∃ L > 0, ∃ D > 0, Small fun e =>
      ∀ u v, G.Ends a b h u v → Valid g (G.A 0) (G.R 0) J a b e →
      let S := chainScale k m e
      G.GroupPass k J ws u v B L S ∧
      G.MapControl k J ws S u v D (G.blockFlow J e) (G.transferLine u v) := by
  obtain ⟨B,hB,M,hM,hm⟩ := hp.group_pass hw hh
  obtain ⟨K,hK,hk⟩ := hp.short.bottom_bound J (k+1) hh
  obtain ⟨C,hc⟩ := (block_cost n g).exists
  have hC := hc.pos
  refine ⟨B,hB,M,hM,C^2*K+C^2+C^2*M,by positivity,?_⟩
  filter_upwards [hm,hk] with e hv hl u v he hr
  exact ⟨hv u v he,(hv u v he).polynomial hp.short hh he hr hc hK hl.1 (hl.2 u v he)⟩

end Graded
end ReturnLaws
