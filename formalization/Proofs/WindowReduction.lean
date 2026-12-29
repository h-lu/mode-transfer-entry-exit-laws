module

public import Statement
public import Proofs.WindowBundle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Validity of the current reduction with the row and the matrix held at their current parameter -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded Reduction

namespace Family
variable (h : W.Family F)
include h

theorem valid_base (J : ℕ) :
    ∃ R > 0, ∀ ξ ∈ ball (0:Vec 1) R, ∀ η ≤ R,
      Reduction.Valid 2 (fun _ => F (coordinate 0 ξ)) (W.basis (F (coordinate 0 ξ))) J W.a W.b η ∧
      ∀ x ∈ Icc W.a W.b, Cyclic W (F (coordinate 0 ξ)) x := by
  let G := W.bundle F
  obtain ⟨R,hR,hp⟩ := tube_args (fun t ht => h.near ht J)
  refine ⟨R,hR,?_⟩
  intro ξ hξ η hη
  have he := hp ξ hξ
  have hh (x) (hx : x ∈ Icc W.a W.b) := he 0 ⟨le_rfl,hR.le⟩ x hx
  have hs (x) (hx : x ∈ Icc W.a W.b) : Separated 2 (G.baseMat ξ x) :=
    (hh x hx).self_of_nhds.1.split.2.2.2
  refine ⟨⟨?_,?_⟩,fun x hx => (hh x hx).self_of_nhds.1⟩
  · intro j hj
    constructor
    · apply SmoothNear.of_eventually
      intro p hu
      have hc : ContinuousAt (fun z : ℝ × ℝ => (ξ,z)) p := by fun_prop
      filter_upwards [hc.eventually (he p.1 ⟨hu.1.1,hu.1.2.trans hη⟩ p.2 hu.2)] with z hz
      exact (hz.2 j hj).basis_smooth.comp z (f := fun z : ℝ × ℝ => (ξ,z)) (by fun_prop)
    intro x hx
    constructor
    · intro s hy
      exact inversePair_iff.mpr ((he s ⟨hy.1,hy.2.trans hη⟩ x hx).self_of_nhds.2 j hj).invertible
    intro i hi
    apply block_coeff (G := G) (ξ := ξ) (j := j) h.rank (hs x hx)
      (hh x hx).self_of_nhds.1.split.2.2.1 _ i hi
    intro m hm
    have hc : ContinuousAt (fun e : ℝ => (ξ,e,x)) 0 := by fun_prop
    exact (hc.eventually (hh x hx)).mono fun _ hq => hq.2 m (hm.trans hj)
  intro j _ x hx
  have h₀ : Separated 2 (G.transformed j (ξ,0,x)) := by simpa using hs x hx
  exact solve_unique h.rank h₀ (coeff (j+1) (fun t => G.transformed j (ξ,t,x)))

theorem reduction (J : ℕ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0),
      Reduction.Valid 2 (fun _ => F p.1) (W.basis (F p.1)) J W.a W.b p.2 ∧
      ∀ x ∈ Icc W.a W.b, Cyclic W (F p.1) x := by
  obtain ⟨R,hR,hv⟩ := h.valid_base J
  have hp : ContinuousAt (fun p : ℝ × ℝ => includeParam p.1) (0,0) :=
    cd_include.continuous.continuousAt.comp continuousAt_fst
  have he : includeParam 0 ∈ ball (0:Vec 1) R := by simp [includeParam,hR]
  filter_upwards [hp.eventually (isOpen_ball.mem_nhds he),
    continuousAt_snd.eventually (gt_mem_nhds hR)] with p hξ hη
  simpa only [readParam] using hv _ hξ p.2 hη.le

end Family

end Window
end ReturnLaws
