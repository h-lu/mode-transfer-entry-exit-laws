module

public import Statement
public import Proofs.NearOutput

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


open ReturnLaws.Oscillation ReturnLaws.Oscillation.Sample

/-- Proposition 5.1, including the real-linear conjugate channels. The
expansion is uniform in the mismatch. The lower estimate is local to a
bounded scaled frequency window with nonzero direct coupling. -/
theorem nearFrequency : Oscillation.NearSpec := by
  intro u hu v hv M hm c hc L _ β hβ
  let A := β * floorMoment M c L
  let B := M * mass c 0
  let K := nearK u v M c
  have hp : 0 < K := nearK_pos _ _ _ _
  have ha : 0 < A := mul_pos hβ (floorMoment_pos _ _ _)
  have hs : Tendsto (fun e => (K + correctionK M c) * lengthScale 1 e)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (length_small 1).const_mul (K + correctionK M c)
  refine ⟨max K (Leading.factor A B),hp.trans_le (le_max_left _ _),?_⟩
  filter_upwards [root_regime,hs.eventually (gt_mem_nhds (half_pos ha))]
    with e r hsmall D ν hd
  dsimp only
  obtain ⟨hr,_,_⟩ := hd.g_deriv hu hv
  have hpos := hc.trans_le hr
  refine ⟨hd.actual e,D.normalizer_ne _ _ _,moment_integrable hc hr _,
    gaussianRoot_pos hpos,moment_zero hpos _,?_⟩
  intro y hy
  let h : Sample D u v M c ν e y := ⟨hu,hv,hm,hc,r,hy,hd⟩
  refine ⟨h.near_error.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) r.log_pos.le
  · intro hξ hb
    rw [root_scale] at hsmall
    exact Leading.mono (le_max_right _ _)
      (hd.bounded_frequency hu hv hm hc hβ r.root hy r.product hp
        hsmall.le h.near_error hξ hb) (norm_nonneg _)

end ReturnLaws
