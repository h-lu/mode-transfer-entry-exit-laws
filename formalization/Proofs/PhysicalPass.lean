module

public import Statement
public import Proofs.PhysicalIteration

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform group transmission before restoring the complementary block -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def oscillating (G : Graded n g 0) (J : ℕ) (ws : List (Window g)) (S : Scale 0)
    (u v : ℝ) (p : ℝ → Line g) :=
  G.multiplier J S ws u v p * Window.oscillation (G.F J S S.e) S.η ws

structure GroupPass (G : Graded n g 0) (k J : ℕ) (ws : List (Window g)) (u v B M : ℝ)
    (S : Scale 0) : Prop where
  tiny : Tiny S
  lines : G.Lines 0 u v
  pairs : OnPairs u v fun s t => ‖G.groupFlow J S t s‖ ≤ M * windowCost k S
  complete : ‖G.groupFlow J S v u‖ ≤ M * S.α^(k-1)
  choice : ∃ p, G.Pieces J S ws u v p
  factor : ∀ p, G.Pieces J S ws u v p → Factor (G.multiplier J S ws u v p) B
  error : ∀ p, G.Pieces J S ws u v p →
    ‖G.groupFlow J S v u - (S.α^(k-1) * G.oscillating J ws S u v p) • G.groupLine u v‖ ≤
      M * S.α^(k-1) * S.η

theorem Transit.transmission (H : G.Transit k J ws a b u v C S)
    (hs : G.Sides k J a b h u v C S.e)
    (he : ‖G.groupFlow J S v u - mat (G.groupFlow J S v u) G.hi G.lo • G.groupLine u v‖ ≤
      K * S.α^(k-1) * S.η) (hp : G.Pieces J S ws u v p) :
    ‖G.groupFlow J S v u - (S.α^(k-1) * G.oscillating J ws S u v p) • G.groupLine u v‖ ≤
      (K + errorCap C ws * (C*C)) * S.α^(k-1) * S.η := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (mat (G.groupFlow J S v u) G.hi G.lo • G.groupLine u v) _).trans
  have h₁ := H.tiny.pos
  have h₂ := H.tiny.eta_pos
  have h₃ := errorCap_pos H.large ws
  have hh : ∀ c d : ℝ, ∀ X : Op g, c • X - d • X = (c-d) • X :=
    fun c d X => (sub_smul c d X).symm
  rw [hh,norm_smul,Real.norm_eq_abs]
  exact (add_le_add he (mul_le_mul (H.entry_error hp) hs.line_size (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

theorem Powers.group_pass (hp : G.Powers k m J a b)
    (hw : Arrangement (G.modelLimit k m J) ws) (hh : 0 < h) :
    ∃ B ≥ 1, ∃ M > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      G.GroupPass k J ws u v B M (chainScale k m e) := by
  obtain ⟨K,hK,hk⟩ := hp.complete_error hw hh
  obtain ⟨L,hL,hl⟩ := hp.complete_bound hw hh
  obtain ⟨C,hC,hc,hs⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hp.transit hw hh).and (hp.short.sides J hh))).exists
  obtain ⟨M,hM,hm,hb,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (‖array g‖^2 * productCap C ws)).and
    ((eventually_ge_atTop L).and (eventually_ge_atTop (K + errorCap C ws * (C*C)))))).exists
  refine ⟨productCap C ws * (2*2),
    one_le_mul_of_one_le_of_one_le (productCap_large hC ws) (by norm_num),M,hM,?_⟩
  filter_upwards [hk,hl,hc,hs] with e h₁ h₂ h₃ h₄ u v hu
  have H := h₃ u v hu
  have D := h₄ u v hu
  have ha := (pow_pos H.tiny.pos (k-1)).le
  refine ⟨H.tiny,D.lines,?_,(h₂ u v hu).trans (mul_le_mul_of_nonneg_right hb ha),H.choice,
    fun _ => H.factor,?_⟩
  · intro s hs t ht
    exact (H.pairs s hs t ht).trans
      (mul_le_mul_of_nonneg_right hm (zero_le_one.trans (H.tiny.window_large k)))
  intro p hP
  exact (H.transmission D (h₁ u v hu) hP).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg ha) H.tiny.eta_pos.le)

end Graded
end ReturnLaws
