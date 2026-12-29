module

public import Statement
public import Proofs.BranchDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Selection of the upper boundary value along the negative ray -/

set_option synthInstance.maxHeartbeats 180000
namespace Branch
open Metric Polynomial
open scoped ComplexConjugate Real
variable {k : ℕ} {d f : Fin k → ℝ} {i j : Fin k} {a b c e l p q r s t u v x y δ ε : ℝ}
  {z w g h G H : ℂ}

private def path (g : ℂ) (t : ℝ) := 1+(t:ℂ)*(g-1)

private theorem path_start (g : ℂ) : path g 0 = 1 := by simp [path]
private theorem path_end (g : ℂ) : path g 1 = g := by simp [path]
private theorem path_im (hg : 0 < g.im) (ht : 0 < t) : 0 < (path g t).im := by
  simpa [path] using mul_pos ht hg

theorem upper_interior (hk : 0 < k) (d : Fin k → ℝ) (hg : 0 < g.im) :
    0 < (selected d g).im := by
  obtain ⟨p,hp,he⟩ := slope_positive hk d zero_lt_one
  rw [Complex.ofReal_one] at he
  have h1 : path g 0 ∈ Complex.slitPlane := by
    rw [path_start,Complex.mem_slitPlane_iff]
    exact .inl (by simp)
  have hd : HasDerivAt (path g) (g-1) 0 := by
    unfold path
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using! ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const
      (g-1)).const_add 1
  have ha := (inverse_deriv hk d h1).comp 0 hd
  rw [path_start,he] at ha
  have hi : 0 < ((p:ℂ)⁻¹*(g-1)).im := by
    rw [← Complex.ofReal_inv]
    simpa using mul_pos (inv_pos.mpr hp) hg
  have hv := Complex.continuous_im.continuousAt.tendsto.comp ha.tendsto_slope_zero_right
  obtain ⟨s,hs,hs',hs''⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      (hv.eventually (lt_mem_nhds hi)))).exists
  have h0 := (positive hk d zero_lt_one).2
  rw [Complex.ofReal_one] at h0
  have hs0 : 0 < (selected d (path g s)).im := by
    change 0 < (s⁻¹ • (selected d (path g (0+s)) - selected d (path g 0))).im at hs''
    rw [zero_add,path_start,Complex.smul_im,Complex.sub_im,h0,sub_zero,smul_eq_mul] at hs''
    exact pos_of_mul_pos_right hs'' (inv_pos.mpr hs).le
  have hc : ContinuousOn (fun t => (selected d (path g t)).im) (Icc s 1) := by
    intro x hx
    have hl := continuous_slit hk d (Complex.mem_slitPlane_iff.mpr
      (Or.inr (path_im hg (hs.trans_le hx.1)).ne'))
    have hf : Continuous (path g) := by unfold path; fun_prop
    exact (Complex.continuous_im.continuousAt.comp (hl.comp hf.continuousAt)).continuousWithinAt
  by_contra! hn
  rw [← path_end g] at hn
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (le_of_lt hs') hc ⟨hn,hs0.le⟩
  have ht' := product_real_im d hz
  rw [(top hk d _).root] at ht'
  exact (path_im hg (hs.trans_le ht.1)).ne' ht'

theorem upper_closed (hk : 0 < k) (d : Fin k → ℝ) (hg : 0 ≤ g.im) :
    0 ≤ (selected d g).im := by
  rcases hg.eq_or_lt with h|h
  · exact (selection hk d g).2 h.symm
  · exact (upper_interior hk d h).le

theorem boundary {E : Type*} {L : Filter E} {D : E → Fin k → ℝ} {U : E → ℂ}
    (hk : 0 < k) (hd : Tendsto D L (𝓝 d)) (hg : Tendsto U L (𝓝 g))
    (hn : g ≠ 0) (hu : ∀ᶠ i in L, 0 ≤ (U i).im) :
    Tendsto (fun i => selected (D i) (U i)) L (𝓝 (selected d g)) := by
  apply convergence hk hd hg (Eventually.of_forall fun i => top hk (D i) (U i))
  intro w hw he
  exact Upper.unique ⟨hw,fun _ => he (hu.mono fun i hi => upper_closed hk (D i) hi)⟩
    (selection hk d g) hk hn

end Branch
end ReturnLaws
