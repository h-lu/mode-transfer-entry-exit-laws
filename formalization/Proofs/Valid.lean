module

public import Statement
public import Proofs.FrameJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform validity through any prescribed finite order -/

set_option synthInstance.maxHeartbeats 160000
namespace Graded
open Reduction
variable {n g q k : ℕ} {G : Graded n g q} {a b : ℝ}

theorem Short.valid (h : G.Short k a b) (J : ℕ) :
    ∃ r > 0, ∀ ξ ∈ Metric.ball (0 : Vec q) r,
      Valid g (G.A ξ) (G.R ξ) J a b r := by
  obtain ⟨s,hs,ht⟩ := tube_args (fun x hx => h.near hx J)
  obtain ⟨_,hg,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,hu,hw⟩ := h.1
  let r := min s u
  have hr : 0 < r := lt_min hs hu
  refine ⟨r,hr,?_⟩
  intro ξ hξ
  have hξs := Metric.ball_subset_ball (min_le_left s u) hξ
  have hξu := Metric.ball_subset_ball (min_le_right s u) hξ
  have he (t : ℝ) (ht' : t ∈ Icc 0 r) (x : ℝ) (hx : x ∈ Icc a b) :=
    ht ξ hξs t ⟨ht'.1,ht'.2.trans (min_le_left s u)⟩ x hx
  have hsep (x : ℝ) (hx : x ∈ Icc a b) : Separated g (G.baseMat ξ x) :=
    (he 0 ⟨le_rfl,hr.le⟩ x hx).self_of_nhds.1
  constructor
  · intro j hj
    constructor
    · apply SmoothNear.of_eventually
      intro p hp
      have hc : ContinuousAt (fun z : ℝ × ℝ => (ξ,z)) p := by fun_prop
      filter_upwards [hc.eventually (he p.1 hp.1 p.2 hp.2)] with z hz
      exact (hz.2 j hj).basis_smooth.comp z (f := fun z : ℝ × ℝ => (ξ,z)) (by fun_prop)
    · intro x hx
      constructor
      · intro t ht'
        exact inversePair_iff.mpr ((he t ht' x hx).self_of_nhds.2 j hj).invertible
      · intro i hi
        apply block_coeff (j := j) hg (hsep x hx) (hw ξ hξu x hx).2 _ i hi
        intro m hm
        have hc : ContinuousAt (fun e : ℝ => (ξ,e,x)) 0 := by fun_prop
        filter_upwards [hc.eventually (he 0 ⟨le_rfl,hr.le⟩ x hx)] with e he
        exact he.2 m (hm.trans hj)
  · intro j _ x hx
    have h₀ : Separated g (G.transformed j (ξ,0,x)) := by simpa using hsep x hx
    exact solve_unique hg h₀ (coeff (j+1) (fun t => G.transformed j (ξ,t,x)))

end Graded
end ReturnLaws

