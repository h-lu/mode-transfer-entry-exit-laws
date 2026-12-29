module

public import Statement
public import Proofs.SignedSigns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform nonvanishing on each exterior half of a signed chain -/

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

local notation "B" => G.angular k m (chainOrder k m)

theorem shows_near (hw : Arrangement (G.circle m) ws) (hy : (y,x) ∈ angles ws a b) :
    ∀ᶠ d : Angle in 𝓝 (0,y,x), compatible m G.c d →
      (d.2.1 ≤ 0 → Shows G.lo (B d)) ∧ (0 ≤ d.2.1 → Shows G.hi (B d)) := by
  by_cases he : compatible m G.c (0,y,x)
  · obtain ⟨hl,hr⟩ := hc.both_signs hw hy he
    have ht : ContinuousAt B (0,y,x) :=
      (hc.short.angular_smooth hy.1.2 0 y m (chainOrder k m)).continuousAt
    have hu : ContinuousAt (fun d : Angle => d.2.1) (0,y,x) := by fun_prop
    have ha : ∀ᶠ d : Angle in 𝓝 (0,y,x), d.2.1 ≤ 0 → Shows G.lo (B d) := by
      rcases le_or_gt y 0 with h|h
      · exact (ht.eventually (hl h).near).mono fun _ h _ => h
      filter_upwards [hu.eventually (lt_mem_nhds h)] with d hd hy'
      exact (not_lt.mpr hy' hd).elim
    have hb : ∀ᶠ d : Angle in 𝓝 (0,y,x), 0 ≤ d.2.1 → Shows G.hi (B d) := by
      rcases le_or_gt 0 y with h|h
      · exact (ht.eventually (hr h).near).mono fun _ h _ => h
      filter_upwards [hu.eventually (gt_mem_nhds h)] with d hd hy'
      exact (not_lt.mpr hy' hd).elim
    exact (ha.and hb).mono fun _ h _ => h
  exact (incompatible_near he).mono fun _ h hu => (h hu).elim

theorem exterior_signs (hw : Arrangement (G.circle m) ws) :
    Small fun r => ∀ t, Outside ws t → G.c+r^m*t ∈ Icc a b →
      (t ≤ 0 → Shows G.lo (F r t)) ∧ (0 ≤ t → Shows G.hi (F r t)) := by
  let T := fun r : ℝ => fun d : ℝ × ℝ => compatible m G.c (r,d) →
    (d.1 ≤ 0 → Shows G.lo (B (r,d))) ∧ (0 ≤ d.1 → Shows G.hi (B (r,d)))
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∀ d ∈ angles ws a b, T r d := by
    apply compact_filter (P := T) (compact_angles ws a b)
    rintro ⟨y,x⟩ hy
    rw [← nhds_prod_eq]
    exact hc.shows_near hw hy
  filter_upwards [ScaleLimit.pos,hu.filter_mono nhdsWithin_le_nhds] with r hr hd t ht hx
  have hf := hd _ (angle_mem ht hx) (sweep_compatible m G.c r t)
  change (Real.arctan t ≤ 0 → Shows G.lo (B (sweep m G.c r t))) ∧
    (0 ≤ Real.arctan t → Shows G.hi (B (sweep m G.c r t))) at hf
  rw [hc.powers.clock hr hx] at hf
  exact ⟨fun ht => Pass.back (hf.1 ((Real.arctan_strictMono.monotone ht).trans_eq Real.arctan_zero))
    (Real.cos_arctan_pos t),fun ht => Pass.back (hf.2 (Real.arctan_nonneg.mpr ht))
    (Real.cos_arctan_pos t)⟩

end Chain

end Graded
end ReturnLaws
