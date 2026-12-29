module

public import Statement
public import Proofs.PhysicalSides

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One improvement of the upper-group estimate using a shorter pair of sections -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window
namespace Sides
variable (H : G.Sides k J a b h u v C S.e)
include H

theorem shorter : G.Ends a b (h/2) (u+h/2) v ∧ G.Ends a b (h/2) u (v-h/2) := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := H.ends
  have hh := H.pos
  unfold Ends
  simp only [mem_Icc]
  constructor <;> constructor <;> constructor <;> linarith

theorem loss (hM : ∀ s t, G.Ends a b (h/2) s t → ‖G.groupFlow J S t s‖ ≤ M) :
    ‖G.groupFlow J S v u - mat (G.groupFlow J S v u) G.hi G.lo • G.groupLine u v‖ ≤
      ((1+C)*directionCost C)*S.e*M := by
  let V := G.groupFlow J S
  let P := projector (G.star J 0 0 u)
  let Q := projector (G.star J 0 0 v)
  have hi := H.ends.sub
  have ht := (H.ends.lt H.pos).le
  have h₀ := hi (left_mem_Icc.mpr ht)
  have h₁ := hi (right_mem_Icc.mpr ht)
  have hξ : S.ξ = 0 := Subsingleton.elim _ _
  have hv : V = flow (G.star J 0 S.e) S.e := by unfold V groupFlow; rw [hξ]
  have chain (x) (hx : x ∈ Icc a b) : V v x * V x u = V v u := by
    rw [hv]
    exact flow_chain G.dim_pos (H.short.star_cont J S.e) h₁ hx h₀
  obtain ⟨hs,hr⟩ := H.shorter
  have hL := chain _ (hs.sub (left_mem_Icc.mpr (hs.lt (half_pos H.pos)).le))
  have hR := chain _ (hr.sub (right_mem_Icc.mpr (hr.lt (half_pos H.pos)).le))
  have hA := hM _ _ hs
  have hB := hM _ _ hr
  have hM' := (norm_nonneg _).trans hA
  have hP : ‖V v u - V v u * P‖ ≤ directionCost C*S.e*M := by
    rw [← hL,mul_assoc,← mul_sub,mul_comm _ M]
    apply (norm_mul_le _ _).trans
    refine mul_le_mul hA ?_ (norm_nonneg _) hM'
    rw [hv]
    exact H.left.input
  have hQ : ‖V v u - Q * V v u‖ ≤ directionCost C*S.e*M := by
    rw [← hR,← mul_assoc,← sub_mul]
    apply (norm_mul_le _ _).trans
    have he : ‖V v (v-h/2) - Q * V v (v-h/2)‖ ≤ directionCost C*S.e := by
      rw [hv]
      exact H.right.output
    exact mul_le_mul he hB (norm_nonneg _) ((norm_nonneg _).trans he)
  rw [← H.select]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Q * V v u) _).trans
  change _ + ‖Q * V v u - Q * V v u * P‖ ≤ _
  rw [mul_assoc,← mul_sub]
  exact (add_le_add hQ ((norm_mul_le _ _).trans (mul_le_mul H.right.finish hP
    (norm_nonneg _) (zero_le_one.trans H.large)))).trans_eq (by ring)

end Sides

end Graded
end ReturnLaws
