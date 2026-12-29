module

public import Statement
public import Proofs.LateStrip

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Moving limits with possible endpoint discontinuities -/

namespace Graph
namespace MovingInterval
variable {a b x y z r K : ℝ} {f g : ℝ → ℝ} {E : Type} {l : Filter E}
  {L R : E → ℝ} {F : E → ℝ → ℝ}

theorem almost (x : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x := by
  rw [ae_iff]
  simp

theorem bounded (hab : a ≤ b) (hc : ContinuousOn f (Ioc a b))
    (hb : ∀ t ∈ Ioc a b, |f t| ≤ K) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hi : IntegrableOn (fun _ => K) (Ioc a b) := integrableOn_const (by simp)
  exact hi.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht)

theorem product (hab : a ≤ b) (hc : ContinuousOn f (Ioc a b))
    (hb : ∀ t ∈ Ioc a b, |f t| ≤ K) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  exact Integrable.bdd_mul (c := K) hg (hc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht)

theorem pointwise (ha : Tendsto L l (𝓝 a)) (hb : Tendsto R l (𝓝 b))
    (hc : ∀ z ∈ Ioo a b, Tendsto (fun i => F i z) l (𝓝 (f z)))
    (hz : z ≠ a) (hz' : z ≠ b) :
    Tendsto (fun i => (Ioc (L i) (R i)).indicator (F i) z) l (𝓝 ((Ioc a b).indicator f z)) := by
  rcases hz.lt_or_gt with h|h
  · rw [indicator_of_notMem (fun hz : z ∈ Ioc a b => h.not_ge hz.1.le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [ha.eventually (lt_mem_nhds h)] with i hi
    exact (indicator_of_notMem (fun hz : z ∈ Ioc (L i) (R i) => hi.not_ge hz.1.le) _).symm
  rcases hz'.lt_or_gt with h'|h'
  · rw [indicator_of_mem (show z ∈ Ioc a b from ⟨h,h'.le⟩)]
    apply (hc z ⟨h,h'⟩).congr'
    filter_upwards [ha.eventually (gt_mem_nhds h),hb.eventually (lt_mem_nhds h')] with i hi hj
    exact (indicator_of_mem (show z ∈ Ioc (L i) (R i) from ⟨hi,hj.le⟩) _).symm
  rw [indicator_of_notMem (fun hz : z ∈ Ioc a b => h'.not_ge hz.2)]
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.eventually (gt_mem_nhds h')] with i hi
  exact (indicator_of_notMem (fun hz : z ∈ Ioc (L i) (R i) => hi.not_ge hz.2) _).symm

theorem limit [l.IsCountablyGenerated] (ha : Tendsto L l (𝓝 a)) (hb : Tendsto R l (𝓝 b))
    (hab : a ≤ b) (hK : 0 ≤ K) (hs : ∀ᶠ i in l,
      L i ≤ R i ∧ Ioc (L i) (R i) ⊆ Ioc x y ∧ IntervalIntegrable (F i) volume (L i) (R i) ∧
        ∀ z ∈ Ioc (L i) (R i), |F i z| ≤ K)
    (hc : ∀ z ∈ Ioo a b, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    Tendsto (fun i => ∫ t in L i..R i, F i t) l (𝓝 (∫ t in a..b, f t)) := by
  let B := (Ioc x y).indicator (fun _ => K)
  let H := fun i => (Ioc (L i) (R i)).indicator (F i)
  have hB : Integrable B :=
    (integrableOn_const (by simp : volume (Ioc x y) ≠ ⊤)).integrable_indicator measurableSet_Ioc
  have hH : ∀ᶠ i in l, Integrable (H i) := by
    filter_upwards [hs] with i hi
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hi.1).mp hi.2.2.1).integrable_indicator
      measurableSet_Ioc
  have hm : ∀ᶠ i in l, ∀ᵐ z ∂volume, ‖H i z‖ ≤ B z := by
    filter_upwards [hs] with i hi
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Ioc (L i) (R i)
    · unfold H B
      rw [indicator_of_mem hz,Real.norm_eq_abs,indicator_of_mem (hi.2.1 hz)]
      exact hi.2.2.2 _ hz
    unfold H B
    rw [indicator_of_notMem hz,norm_zero]
    exact indicator_nonneg (fun _ _ => hK) _
  have he : ∀ᵐ z ∂volume, Tendsto (fun i => H i z) l (𝓝 ((Ioc a b).indicator f z)) := by
    filter_upwards [almost a,almost b] with z hz hz'
    exact pointwise ha hb hc hz hz'
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (hH.mono fun _ hi => hi.aestronglyMeasurable) hm hB he
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hab] at ht
  apply ht.congr'
  filter_upwards [hs] with i hi
  unfold H
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hi.1]

end MovingInterval
end Graph
end ReturnLaws
