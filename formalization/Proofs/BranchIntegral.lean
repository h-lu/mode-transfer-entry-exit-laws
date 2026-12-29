module

public import Statement
public import Proofs.BranchMajorant

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiation of the action and convergence at the upper boundary -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

def action (d : Fin k → ℝ) (g : ℂ) := ∫ t in Ioi (0:ℝ), shift d g t

def inverseSlope (d : Fin k → ℝ) (g : ℂ) (t : ℝ) := (slope (line d t) (shift d g t))⁻¹

theorem derivative_cont (hk : 0 < k) (d : Fin k → ℝ) (hg : g ∈ Complex.slitPlane) :
    Continuous (inverseSlope d g) := by
  have hn (t : ℝ) : product (line d t) (shift d g t) ≠ 0 :=
    (top hk _ _).root.trans_ne (Complex.slitPlane_ne_zero hg)
  have hc := shift_cont_slit hk d hg
  apply Continuous.inv₀ _ (fun t => slope_ne hk (line d t) hg)
  change Continuous (fun t => slope (line d t) (shift d g t))
  simp_rw [fun t => sum_formula (hn t)]
  apply Continuous.mul
  · apply continuous_finsetSum
    exact fun j _ => (hc.sub (Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (line_cont d)))).inv₀ (fun t => factor_ne (hn t) j)
  · exact prod_cont.comp ((line_cont d).prodMk hc)

namespace Peak
variable (hd : Peak d i)
include hd

theorem integrable_of_cont (hk : 3 ≤ k) (hg : Continuous (shift d g)) :
    IntegrableOn (shift d g) (Ioi 0) := by
  obtain ⟨B,hB,hb⟩ := hd.majorant hk (show 1 ≤ ‖g‖+1 by simp)
  exact hB.integrableOn.mono' hg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb g (lt_add_one _) t (le_of_lt ht))

theorem boundary_limit {E : Type*} {L : Filter E} [L.IsCountablyGenerated] {U : E → ℂ}
    (hk : 3 ≤ k) (hg : Tendsto U L (𝓝 g)) (hn : g ≠ 0) (hu : ∀ᶠ j in L, 0 ≤ (U j).im) :
    Tendsto (fun j => action d (U j)) L (𝓝 (action d g)) := by
  obtain ⟨B,hB,hb⟩ := hd.majorant hk (show 1 ≤ ‖g‖+1 by simp)
  apply tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun j => shift d (U j)) (f := shift d g) B _ _ hB.integrableOn
  · exact Eventually.of_forall fun t => boundary (by omega) tendsto_const_nhds hg hn hu
  · filter_upwards [hu,hg.eventually (eventually_ne_nhds hn)] with j hj hn'
    exact (shift_cont (by omega) d hn' hj).aestronglyMeasurable
  · filter_upwards [hg.norm.eventually (gt_mem_nhds (lt_add_one _))] with j hj
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb (U j) hj t (le_of_lt ht)

theorem analytic (hk : 3 ≤ k) : DifferentiableOn ℂ (action d) Complex.slitPlane := by
  intro g hg
  have hn : 0 < k := by omega
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (Complex.isOpen_slitPlane.mem_nhds hg)
  have hp : 0 < r/2 := by positivity
  let S := ball g (r/2)
  have hh (w) (hw : w ∈ S) : closedBall w (r/2) ⊆ closedBall g r :=
    closedBall_subset_closedBall' (by have := mem_ball.mp hw; linarith)
  have hi (w) (hw : w ∈ S) : w ∈ Complex.slitPlane := hs (hh w hw (mem_closedBall_self hp.le))
  obtain ⟨B,hB,hb⟩ := hd.majorant hk (show 1 ≤ r+‖g‖+1 by linarith [norm_nonneg g])
  have hbd : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ w ∈ S, ‖inverseSlope d w t‖ ≤ B t / (r/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have hf : DifferentiableOn ℂ (selected (line d t)) Complex.slitPlane :=
      fun _ hx => (inverse_deriv hn _ hx).differentiableAt.differentiableWithinAt
    change ‖(slope (line d t) (selected (line d t) w))⁻¹‖ ≤ _
    rw [← (inverse_deriv hn _ (hi w hw)).deriv]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hp
      (hf.diffContOnCl_ball ((hh w hw).trans hs))
    intro z hz
    apply hb z _ t (le_of_lt ht)
    have h := mem_closedBall.mp (hh w hw (sphere_subset_closedBall hz))
    exact (norm_le_norm_sub_add z g).trans_lt (by rw [← dist_eq_norm]; linarith)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := shift d) (F' := inverseSlope d) (ball_mem_nhds g hp)
    ((Complex.isOpen_slitPlane.eventually_mem hg).mono fun w hw =>
      (shift_cont_slit hn d hw).aestronglyMeasurable)
    (hd.integrable_of_cont hk (shift_cont_slit hn d hg))
    (derivative_cont hn d hg).aestronglyMeasurable hbd (hB.div_const _).integrableOn
    (Eventually.of_forall fun t w hw => inverse_deriv hn (line d t) (hi w hw))
  exact he.2.differentiableAt.differentiableWithinAt
end Peak

end Branch
end ReturnLaws
