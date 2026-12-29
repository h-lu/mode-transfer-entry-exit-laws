module

public import Statement
public import Proofs.BranchSelection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Stability of the rightmost-root test even at collisions -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

theorem prod_cont : Continuous (fun p : (Fin k → ℝ) × ℂ => product p.1 p.2) := by
  unfold product
  fun_prop

theorem near_diagonal (hk : 0 < k) (hz : product d z = g) (hg : ‖g‖ < r) (hr : 1 ≤ r) :
    ∃ i, ‖z-(d i:ℂ)‖ < r := by
  obtain ⟨w,hw,he⟩ := distance (d := d) (z := z) (g := 0) hk (zero_lt_one.trans_le hr)
    (by rw [sub_zero,hz]; exact hg.trans_le (le_self_pow₀ hr hk.ne'))
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hw
  exact ⟨i,by rwa [sub_eq_zero.mp hi] at he⟩

theorem root_bound (hk : 0 < k) (hz : product d z = g) : ‖z‖ ≤ ‖g‖+1+‖d‖ := by
  obtain ⟨i,hi⟩ := near_diagonal hk hz (lt_add_one ‖g‖) (le_add_of_nonneg_left (norm_nonneg _))
  refine (norm_le_norm_sub_add z (d i : ℂ)).trans (add_le_add hi.le ?_)
  rw [Complex.norm_real]
  exact norm_le_pi_norm d i

variable {E : Type*} {L : Filter E} {D : E → Fin k → ℝ} {U Z : E → ℂ}

theorem prod_lim (hd : Tendsto D L (𝓝 d)) (hz : Tendsto Z L (𝓝 z)) :
    Tendsto (fun i => product (D i) (Z i)) L (𝓝 (product d z)) :=
  prod_cont.continuousAt.tendsto.comp (hd.prodMk_nhds hz)

theorem closed [L.NeBot] (hk : 0 < k) (hd : Tendsto D L (𝓝 d))
    (hg : Tendsto U L (𝓝 g)) (hz : Tendsto Z L (𝓝 z))
    (ht : ∀ᶠ i in L, Top (D i) (U i) (Z i)) : Top d g z := by
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (prod_lim hd hz) hg
    (ht.mono fun _ h => h.root),?_⟩
  intro w hw
  by_contra! hn
  let r := (w.re-z.re)/2
  have hr : 0 < r := by unfold r; linarith
  have hl := ((prod_lim hd (tendsto_const_nhds (x := w))).sub hg).norm
  rw [hw,sub_self,norm_zero] at hl
  have hq := Complex.continuous_re.continuousAt.tendsto.comp hz
  obtain ⟨i,hi,he,hi'⟩ := (ht.and ((hl.eventually (gt_mem_nhds (pow_pos hr k))).and
    (hq.eventually (gt_mem_nhds (show z.re < w.re-r by unfold r; linarith))))).exists
  obtain ⟨y,hy,hy'⟩ := distance (d := D i) (z := w) (g := U i) hk hr he
  have hle : w.re-y.re < r := (Complex.re_le_norm (w-y)).trans_lt hy'
  exact (hi.upper _ hy).not_gt (lt_of_lt_of_le hi' (by linarith : w.re-r ≤ y.re))

theorem convergence (hk : 0 < k) (hd : Tendsto D L (𝓝 d)) (hg : Tendsto U L (𝓝 g))
    (ht : ∀ᶠ i in L, Top (D i) (U i) (Z i))
    (he : ∀ w, Top d g w → ((∀ᶠ i in L, 0 ≤ (Z i).im) → 0 ≤ w.im) → w = z) :
    Tendsto Z L (𝓝 z) := by
  apply (isCompact_closedBall (0:ℂ) (‖g‖+1+1+(‖d‖+1))).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [ht,hg.norm.eventually (gt_mem_nhds (lt_add_one _)),
      hd.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi hg' hd'
    rw [mem_closedBall,dist_zero_right]
    exact (root_bound hk hi.root).trans
      (add_le_add (add_le_add_left hg'.le _) hd'.le)
  intro w _ hw
  have hn : (comap Z (𝓝 w) ⊓ L).NeBot := by
    simpa only [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] using hw
  have hw' : Tendsto Z (comap Z (𝓝 w) ⊓ L) (𝓝 w) := tendsto_comap.mono_left inf_le_left
  apply he w (closed hk (hd.mono_left inf_le_right) (hg.mono_left inf_le_right)
    hw' (ht.filter_mono inf_le_right))
  intro hi
  exact ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hw')
    (hi.filter_mono inf_le_right)

end Branch
end ReturnLaws
