module

public import Statement
public import Proofs.ShotSigns

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## First-order variation of the signed nonlinear coefficient -/

theorem smooth_diagonal {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : E} {p : ℕ} {f : E → F [×p]→L[ℝ] G} {v : E → F}
    (hf : ContDiffAt ℝ ∞ f q) (hv : ContDiffAt ℝ ∞ v q) :
    ContDiffAt ℝ ∞ (fun x => f x (fun _ => v x)) q := by
  induction p with
  | zero =>
    have he : (fun x => f x (fun _ => v x)) = (continuousMultilinearCurryFin0 ℝ F G) ∘ f := by
      funext x
      rw [Function.comp_apply,continuousMultilinearCurryFin0_apply]
      exact congrArg (fun z => f x z) (Subsingleton.elim _ _)
    rw [he]
    exact (continuousMultilinearCurryFin0 ℝ F G).contDiff.contDiffAt.comp _ hf
  | succ p ih =>
    let B := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => F) G
    have hc := (B.contDiff.contDiffAt.comp q hf).clm_apply hv
    convert ih hc using 1
    funext x
    change f x _ = B (f x) (v x) _
    rw [continuousMultilinearCurryLeftEquiv_apply]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

set_option synthInstance.maxHeartbeats 160000
namespace Feedback
variable {s j p i : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

namespace Admissible
variable (h : D.Admissible fromU)
include h

theorem unit_jet (j : ℕ) : JetClose j D.P.unit D.r₀ D.P.b := by
  have hs := (JetClose.fixed (contDiffAt_const (c := D.σ) (n := (j:ℕ∞ω)))).smul
    (h.regular.dir_close h.controlled h.regular.span j)
  refine hs.congr ?_ (EventuallyEq.rfl)
  filter_upwards [h.sign.prod_inl (𝓝 D.P.b),h.controlled.2.1.prod_inl (𝓝 D.P.b)] with z hz he
  rw [D.P.unit_eq he,hz]

theorem dual_jet (j : ℕ) : JetClose j D.P.dual D.l₀ D.P.b := by
  have hs := (JetClose.fixed (contDiffAt_const (c := D.σ) (n := (j:ℕ∞ω)))).smul
    (h.regular.dual_close h.controlled h.regular.span j)
  refine hs.congr ?_ (EventuallyEq.rfl)
  filter_upwards [h.sign.prod_inl (𝓝 D.P.b),h.controlled.2.1.prod_inl (𝓝 D.P.b)] with z hz he
  rw [D.P.dual_eq he,hz]


theorem leading_jet (j : ℕ) : JetClose j (fun e x => D.homogeneous x (D.P.unit e x) e)
    (fun x => D.homogeneous x (D.r₀ x) 0) D.P.b := by
  obtain ⟨r,hr,hm⟩ := h.localN
  have hs := partialN (D := D) (x := D.P.b) (e := 0) (y := 0)
    (hm.1.at_point ⟨⟨by linarith,by linarith⟩,rfl,rfl⟩) (D.p+1)
  have hp := ((JetClose.parameter j D.P.b).pair
    (JetClose.fixed (g := fun x : ℝ => x) contDiffAt_id)).pair (h.unit_jet j)
  exact hp.map (H := fun z => D.homogeneous z.1.2 z.2 z.1.1)
    ((contDiffAt_const (c := ((D.p+1).factorial:ℝ)⁻¹)).smul (smooth_diagonal
      (hs.comp (((0:ℝ),D.P.b), D.r₀ D.P.b) (f := fun z : (ℝ × ℝ) × Vec s => (z.1.2,(0:Vec s),z.1.1)) (by fun_prop))
      contDiffAt_snd))

theorem coefficient :
    ∃ C > 0, ∀ᶠ z in tube D.P.b,
      |D.projected z.1 z.2 - D.c| ≤ C*(|z.2-D.P.b| + z.1) := by
  have hj := (h.dual_jet 1).clm (h.leading_jet 1)
  obtain ⟨M,hM,hb⟩ := tube_bound hj.value
  obtain ⟨K,U,hU,hl⟩ := hj.model.exists_lipschitzOnWith
  refine ⟨M+K,by positivity,?_⟩
  filter_upwards [hb,tube_pos _,(eventually_mem_set.mpr hU).prod_inr (𝓝[>] (0:ℝ))]
    with z hz he ht
  apply le_trans (abs_sub_le _ _ _)
  rw [Real.norm_eq_abs] at hz
  have hv := hl.dist_le_mul _ ht _ (mem_of_mem_nhds hU)
  rw [Real.dist_eq,Real.dist_eq] at hv
  apply (add_le_add hz hv).trans
  linarith only [mul_nonneg hM.le (abs_nonneg (z.2-D.P.b)),mul_nonneg K.coe_nonneg he.le]

end Admissible
end Feedback
end ReturnLaws
