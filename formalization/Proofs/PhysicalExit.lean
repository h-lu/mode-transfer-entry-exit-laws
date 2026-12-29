module

public import Statement
public import Proofs.PhysicalUniform
public import Proofs.PhysicalPosition
public import Proofs.PhysicalRelative
public import Proofs.PhysicalUpper

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## All three loss regimes at the same fixed depth -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

theorem fit_two (A B : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ tol > 0, tol ≤ 1 ∧ A*tol < a ∧ B*tol < b := by
  obtain ⟨t,ht,h₀,h₁,h₂⟩ := (ScaleLimit.pos.and
    ((ScaleLimit.id_zero.eventually (gt_mem_nhds zero_lt_one)).and
      ((ScaleLimit.mul_small A ha).and (ScaleLimit.mul_small B hb)))).exists
  exact ⟨t,ht,le_of_lt h₀,h₁,h₂⟩

theorem negligible (G : Graded n g q) (hr : ScaleRange k ζ L) (hκ : 0 < κ) :
    ∀ᶠ S in G.scales k ζ L, Real.exp (-κ/S.η) ≤ S.η := by
  filter_upwards [(Short.eta G hr).eventually (ScaleLimit.linear hκ 1)] with S he
  rwa [one_mul] at he

theorem UniformMeasures.exit_law
    (hu : G.UniformMeasures k K D X j β ζ L u v R₀ C₀ depth R CK γ δ χ M μ C τ W D₀)
    (hr : ScaleRange k ζ L) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hm : 0 < μ) (hD : 0 < D₀) :
    G.ExitLaw k K D X δ j β ζ L u v R₀ C₀ depth R CK := by
  refine ⟨?_,?_,?_⟩
  · intro A t ht
    obtain ⟨tol,hp,ht',hs,hl⟩ := fit_two (|A|+1+W+2) (locationCost M A W δ) hm ht
    apply current_iff.mpr
    filter_upwards [current_iff.mp (hu _ hp ht')] with S hh hi hj hw
    exact (hh hi hj).exactEntry.position hw hs.le hl.le
  · intro κ hκ
    obtain ⟨tol,hp,ht',hs,_⟩ := fit_two (|depth-κ|+1+W+2) 1 hm one_pos
    refine ⟨accuracyCost M δ (8*D₀+4*C),accuracy_pos hM _ _,current_iff.mpr ?_⟩
    have hη := Short.eta G hr
    filter_upwards [current_iff.mp (hu _ hp ht'),G.negligible hr hκ,
      hη.eventually (ScaleLimit.mul_small (4*D₀) (by norm_num : (0:ℝ) < 1/2)),
      hη.eventually (ScaleLimit.mul_small (8*D₀+4*C) one_pos)] with S hh hκ' ha hb hi hj hw
    have H := hh hi hj
    dsimp only
    rw [H.product]
    exact H.exactEntry.approximate hw hs.le hD ha.le hκ' hb.le H.residual
  intro A
  obtain ⟨tol,hp,ht',hs,hl⟩ := fit_two (M*(|A|+1)) (1+C+C) hm
    (show 0 < δ/4 by positivity)
  refine ⟨W+M*(|A|+1)+3,current_iff.mpr ?_⟩
  filter_upwards [current_iff.mp (hu _ hp ht'),G.negligible hr one_pos] with S hh he hi hj hw
  exact (hh hi hj).exactEntry.exclude_delayed hw he hs hl.le

end Graded
end ReturnLaws
