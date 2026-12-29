module

public import Statement
public import Proofs.SignedExterior
public import Proofs.ExteriorOrientation
public import Proofs.SignedSimple

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Strict positivity before inserting the oscillation for all admissible choices -/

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

theorem arrangement (hw : G.Choice m ws) : Arrangement (G.circle m) ws := by
  rcases hw with ⟨hp,rfl⟩|⟨_,W,rfl,hW⟩
  · refine ⟨by simp,by simp,fun t _ => ?_⟩
    have hl := (hc.positive_leader hp t).2
    rw [hl.absc_eq]
    exact hl
  exact hW.1

theorem positive_product (hw : G.Choice m ws) (hh : 0 < h) :
    Small fun r => ∀ u v, G.Ends a b h u v →
      let S := powered k m r
      let s := S.t G.c u
      let t := S.t G.c v
      ∀ C, Route (F r) S.η C s t ws → ∀ P : ℝ → Line k, Exterior (F r) s t ws P →
        0 < compose (F r) S.η P t ws s (axis G.lo) G.hi := by
  have ha := hc.arrangement hw
  have he := hc.exterior_signs ha
  have hm := hc.powers.marks hh
  rcases hw with ⟨_,rfl⟩|⟨_,W,rfl,hW⟩
  · have ht (x : ℝ) : Outside ([] : List (Window k)) x := by simp [Outside]
    filter_upwards [ScaleLimit.pos,he,hm,hc.powers.sections hh 0,hc.meet ha (ht 0) le_rfl]
      with r hr hf hn hs hz u v hu
    dsimp only
    intro C hR P hP
    obtain ⟨hl,hg⟩ := hs u v hu
    rw [neg_zero] at hl
    refine hR.positive_empty hP (hn u v hu).1 hl.le hg.le ?_ ?_ hz
    · exact fun x hx => (hf x (ht x) (Powers.sections_mem hr hu ⟨hx.1,hx.2.trans hg.le⟩)).1 hx.2
    exact fun x hx => (hf x (ht x) (Powers.sections_mem hr hu ⟨hl.le.trans hx.1,hx.2⟩)).2 hx.1
  have ht := (hW.1.2.1 W (.head _)).1
  have hl := ht.1.trans hW.2.1
  have hg := hW.2.2.1.trans ht.2.2.1
  have h₁ (x) (hx : x ≤ W.a) : Outside [W] x := by
    intro Z hZ hz
    obtain rfl := List.mem_singleton.mp hZ
    exact hx.not_gt hz.1
  have h₂ (x) (hx : W.b ≤ x) : Outside [W] x := by
    intro Z hZ hz
    obtain rfl := List.mem_singleton.mp hZ
    exact hx.not_gt hz.2
  filter_upwards [ScaleLimit.pos,he,hm,hc.meet ha (h₂ _ le_rfl) hg.le] with r hr hf hn hz u v hu
  dsimp only
  intro C hR P hP
  obtain ⟨hd,hb,hc'⟩ := hR.order.cuts
  refine hR.positive_single hP (hn u v hu).1 hW.2.2.2 ?_ ?_ hz
  · intro x hx
    exact (hf x (h₁ x hx.2) (Powers.sections_mem hr hu
      ⟨hx.1,hx.2.trans (hb.trans hc').le⟩)).1 (hx.2.trans hl.le)
  intro x hx
  exact (hf x (h₂ x hx.1) (Powers.sections_mem hr hu
    ⟨(hd.trans hb).le.trans hx.1,hx.2⟩)).2 (hg.le.trans hx.1)

end Chain

end Graded
end ReturnLaws
