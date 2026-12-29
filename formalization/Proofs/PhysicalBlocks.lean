module

public import Statement
public import Proofs.PhysicalComplement
public import Proofs.WindowProjection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact decomposition of the polynomial propagator -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def pad (n j : ℕ) (X : Op g) : Op n :=
  (insertAt n g j).comp (X.comp (extractAt g n j))

theorem pad_norm {X : Op g} (hi : ‖insertAt n g j‖ ≤ C) (he : ‖extractAt g n j‖ ≤ C)
    (hx : ‖X‖ ≤ K) : ‖pad n j X‖ ≤ C^2*K := by
  have hc := (norm_nonneg _).trans hi
  have hk := (norm_nonneg _).trans hx
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact (mul_le_mul hi ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hx he
    (norm_nonneg _) hk)) (norm_nonneg _) hc).trans_eq (by ring)

theorem BlockCost.top {X : Op g} (hb : BlockCost n g C) (hx : ‖X‖ ≤ K) :
    ‖pad n 0 X‖ ≤ C^2*K :=
  pad_norm ((le_add_of_nonneg_right (norm_nonneg _)).trans hb.sew) hb.fst hx

theorem BlockCost.bottom {X : Op (n-g)} (hb : BlockCost n g C) (hx : ‖X‖ ≤ K) :
    ‖pad n g X‖ ≤ C^2*K :=
  pad_norm ((le_add_of_nonneg_left (norm_nonneg _)).trans hb.sew) hb.snd hx

theorem pad_sub (n j : ℕ) (X Y : Op g) (z : ℝ) :
    pad n j X - z • pad n j Y = pad n j (X - z • Y) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [pad,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,map_sub,map_smul]

theorem Short.block_split (hs : G.Short k a b) (hv : Valid g (G.A 0) (G.R 0) J a b S.e)
    (hu : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    G.blockFlow J S.e t s =
      pad n 0 (G.groupFlow J S t s) + pad n g (G.bottomFlow J S.e t s) := by
  have hf := hs.blocks_cont J S.e
  have hm := hs.star_rate_cont J S.e
  have hd (x) (hx : x ∈ Icc a b) : blockPart g (G.blocks J S.e x) = G.blocks J S.e x :=
    fullPoly_block hv hx _
  have hb : G.groupFlow J S = flow (G.star J 0 S.e) S.e := by
    unfold groupFlow
    rw [show S.ξ = 0 from Subsingleton.elim _ _]
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply,hb]
  change _ = fuse n g (flow (G.star J 0 S.e) S.e t s (fstC g n v))
    (G.bottomFlow J S.e t s (sndC g n v))
  apply vec_eq (g := g)
  · rw [fst_fuse hs.subdim]
    exact project_flow (fstC g n) hf (hs.star_cont J S.e) hm (fun x hx z => by
      rw [fst_block hs.subdim (hd x hx)]
      exact congrArg (fun X : Op g => X (fstC g n z)) (G.fullPoly_group J (0,S.e,x))) hu ht S.e v
  rw [snd_fuse hs.subdim]
  exact project_flow (sndC g n) hf (hs.bottom_cont J S.e) hm
    (fun x hx => snd_block hs.subdim (hd x hx)) hu ht S.e v

end Graded
end ReturnLaws
