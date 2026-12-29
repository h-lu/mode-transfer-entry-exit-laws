module

public import Statement
public import Proofs.PhysicalBlocks
public import Proofs.PhysicalPass

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Quantitative transmission under block insertion and uniform additive errors -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def transferLine (G : Graded n g 0) (u v : ℝ) := pad n 0 (G.groupLine u v)
def paddedFlow (G : Graded n g 0) (J : ℕ) (S : Scale 0) (t s : ℝ) :=
  pad n 0 (G.groupFlow J S t s)

structure MapControl (G : Graded n g 0) (k J : ℕ) (ws : List (Window g)) (S : Scale 0)
    (u v M : ℝ) (V : ℝ → ℝ → Op n) (T : Op n) : Prop where
  tiny : Tiny S
  pairs : OnPairs u v fun s t => ‖V t s‖ ≤ M * windowCost k S
  complete : ‖V v u‖ ≤ M * S.α^(k-1)
  error : ∀ p, G.Pieces J S ws u v p →
    ‖V v u - (S.α^(k-1) * G.oscillating J ws S u v p) • T‖ ≤ M * S.α^(k-1) * S.η

theorem GroupPass.pad (H : G.GroupPass k J ws u v B M S) (hd : BlockCost n g C) :
    G.MapControl k J ws S u v (C^2*M) (G.paddedFlow J S) (G.transferLine u v) := by
  refine ⟨H.tiny,fun s hs t ht => (hd.top (H.pairs s hs t ht)).trans_eq (mul_assoc _ _ _).symm,
    (hd.top H.complete).trans_eq (mul_assoc _ _ _).symm,?_⟩
  intro p hp
  rw [paddedFlow,transferLine,pad_sub]
  exact (hd.top (H.error p hp)).trans_eq (by ring)

theorem MapControl.add_error {V U : ℝ → ℝ → Op n} {T : Op n}
    (H : G.MapControl k J ws S u v M V T)
    (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hb : OnPairs u v fun s t => ‖U t s - V t s‖ ≤ C)
    (he : ‖U v u - V v u‖ ≤ K * S.α^(k-1) * S.η) :
    G.MapControl k J ws S u v (C+K+M) U T := by
  have ht := H.tiny
  have ha := (pow_pos ht.pos (k-1)).le
  have hw := ht.window_large k
  have hd : K*S.α^(k-1)*S.η ≤ (C+K)*S.α^(k-1) :=
    (mul_le_of_le_one_right (mul_nonneg hk ha) ht.fast).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) ha)
  refine ⟨ht,?_,?_,?_⟩
  · intro s hs t ht'
    rw [add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ((hb s hs t ht').trans
      ((le_add_of_nonneg_right hk).trans (le_mul_of_one_le_right (add_nonneg hc hk) hw)))
      (H.pairs s hs t ht'))
  · rw [add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (he.trans hd) H.complete)
  intro p hp
  rw [add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) ha) ht.eta_pos.le)) (H.error p hp))

theorem Tiny.power_error (ht : Tiny S) (k : ℕ) : S.e^(k+1) ≤ S.α^(k-1) * S.η := by
  rw [pow_succ]
  exact mul_le_mul ((pow_le_pow_left₀ ht.eps.le ht.e_alpha k).trans
    (pow_le_pow_of_le_one ht.pos.le ht.alpha (Nat.sub_le _ _))) ht.e_eta ht.eps.le
    (pow_pos ht.pos _).le

end Graded
end ReturnLaws
