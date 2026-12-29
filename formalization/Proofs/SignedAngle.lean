module

public import Statement
public import Proofs.SignedPhase
public import Proofs.WindowPhase
public import Proofs.WindowCurrent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The actual angle is continuous and converges to the imaginary action -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

variable {W : Window k}

omit hc in
theorem as_current (he : 0 < e) :
    G.signedF m e = G.current k m (chainOrder k m) (rootParam k e) := by
  rw [G.current_pos k m _ (rootParam_pos k he),powered_eq G.dim_pos m he,
    rootParam_eq G.dim_pos he]
  rfl

theorem current_limit :
    G.current k m (chainOrder k m) 0 = G.circle m := (G.current_zero _ _ _).trans hc.pencil

theorem window_hyp (hw : G.OnePair m W) : W.Family (G.current k m (chainOrder k m)) := by
  apply hc.powers.family
  rw [hc.pencil]
  exact hw.1.2.1 W (by simp)

theorem phase_law (hn : G.corner m < 0) (hw : G.OnePair m W) : G.PhaseLaw m W := by
  have hW := hc.window_hyp hw
  let F := G.current k m (chainOrder k m)
  let q : ℝ → Window.Param := fun e => (rootParam k e,rootParam k e ^ (k-2*m))
  have hd : Continuous (rootParam k) := Real.continuous_rpow_const (by have := G.dim_pos; positivity)
  have hq : Continuous q := hd.prodMk (hd.pow _)
  have he : q 0 = 0 := by
    have hu : rootParam k 0 = 0 := Real.zero_rpow (by have := G.dim_pos; positivity)
    simp only [q,hu,zero_pow (Nat.sub_pos_of_lt hc.powers.slow).ne']
    rfl
  have hm (e : ℝ) (hu : 0 < e) : G.angle m W e = W.phaseAt F (q e) := by
    rw [angle,as_current (G := G) (m := m) hu,← powered_eq G.dim_pos m hu,
      powered_eta hc.powers.slow (rootParam_pos k hu)]
    rfl
  have hl : W.phaseAt F (q 0) = G.Jplus m * Real.sin (2*Real.pi/k) := by
    rw [he,hW.phase_zero,hc.current_limit]
    exact hc.phase_integral hw hn
  have hc' : ContDiffAt ℝ ∞ (W.phaseAt F) (q 0) := by rw [he]; exact hW.phase_cd
  refine ⟨hc.phase_pos,?_,?_⟩
  · rw [← hl]
    exact ((hc'.continuousAt.comp hq.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (ScaleLimit.pos.mono fun e hu => (hm e hu).symm)
  have hu : ∀ᶠ e in 𝓝 (0:ℝ), ContinuousAt (W.phaseAt F) (q e) :=
    (hq.tendsto 0).eventually (((hc'.of_le (m := 0) (by simp)).eventually (by simp)).mono
      fun _ hx => hx.continuousAt)
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds hu : {e | ContinuousAt (W.phaseAt F) (q e)} ∈ 𝓝[>] (0:ℝ))
  refine ⟨R,hR,?_⟩
  apply ContinuousOn.congr (f := W.phaseAt F ∘ q)
  · exact fun e hx => ((show ContinuousAt (W.phaseAt F) (q e) from hr hx).comp
      hq.continuousAt).continuousWithinAt
  exact fun _ hx => hm _ hx.1

end Chain

end Graded
end ReturnLaws
