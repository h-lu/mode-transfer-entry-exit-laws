module

public import Statement
public import Proofs.SignedPositive
public import Proofs.PhysicalWindowMap
public import Proofs.SignedRoots

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Admissible signed cuts, positive transmission and the current physical map -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Window
variable {ws : List (Window k)} {W : Window k} {C : ℝ} {P : ℝ → Line k}
local notation "F" => G.current k m (chainOrder k m)

theorem has_choice : ∃ ws, G.Choice m ws := by
  rcases lt_or_gt_of_ne hc.corner_ne with hn|hp
  · obtain ⟨W,hw,_⟩ := hc.all_roots.2.2 hn
    exact ⟨[W],.inr ⟨hn,W,rfl,hw⟩⟩
  exact ⟨[],.inl ⟨hp,rfl⟩⟩

theorem signed_windows (hw : G.Choice m ws) :
    Arrangement (G.modelLimit k m (chainOrder k m)) ws := by
  rw [hc.pencil]
  exact hc.arrangement hw

theorem multiplier_pos (hw : G.Choice m ws) (hh : 0 < h) :
    Small fun e => ∀ u v, G.Ends a b h u v → ∀ P, G.Pieces (chainOrder k m) (chainScale k m e)
      ws u v P → 0 < G.multiplier (chainOrder k m) (chainScale k m e) ws u v P := by
  obtain ⟨C,hC⟩ := (hc.powers.routes (hc.signed_windows hw) hh).exists
  apply powered_small G.dim_pos (P := fun S => ∀ u v, G.Ends a b h u v →
    ∀ P, G.Pieces (chainOrder k m) S ws u v P → 0 < G.multiplier (chainOrder k m) S ws u v P)
  filter_upwards [hC,hc.positive_product hw hh,ScaleLimit.pos] with r he hp hr u v hu P hP
  have hi := hp u v hu C (he u v hu).1 P
  rw [current_pos _ _ _ _ hr] at hi
  exact hi hP.1

theorem actual (hw : G.Choice m ws) (hh : 0 < h) :
    ∃ b₁ > 0, ∃ b₂ > b₁, ∃ C > 0, Small fun e => ∀ u v, G.Ends a b h u v →
      G.WindowMap k (chainOrder k m) (chainScale k m e) ws True u v
        (pairBound k (exponent k m)) b₁ b₂ C := by
  obtain ⟨b₁,h₁,b₂,h₂,hc'⟩ := hc.powers.window_map (hc.signed_windows hw)
    (by unfold chainOrder; omega) hh True ((hc.multiplier_pos hw hh).mono
      fun _ he u v hu P hP _ => he u v hu P hP)
  exact ⟨b₁,h₁,b₂,h₂,((eventually_gt_atTop (0:ℝ)).and hc').exists⟩

end Chain

end Graded
end ReturnLaws
