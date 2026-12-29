module

public import Statement
public import Proofs.LateArcIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A terminal comparison and convergence before the last rise -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph

variable {a b c d e t u v w x y z K L M R : ℝ} {f g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
  {n p : ℕ} {X Y : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {H : ℕ → ℝ → ℝ → ℝ}

theorem terminal_barrier (hc : ContinuousOn f (Icc a b)) (ha : 0 < f a) (hb : 0 < f b)
    (hd : ∀ x ∈ Ioo a b, f x ≤ 0 → ∃ v < 0, HasDerivAt f v x) :
    ∀ x ∈ Icc a b, 0 < f x := by
  intro x hx
  by_contra! hv
  let U := Icc a b ∩ f ⁻¹' Iic 0
  have hh : IsCompact U := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u,hu,hm⟩ := hh.exists_isMaxOn ⟨x,hx,hv⟩ continuousOn_id
  have hl : a < u := lt_of_le_of_ne hu.1.1 (by rintro rfl; exact ha.not_ge hu.2)
  have hr : u < b := lt_of_le_of_ne hu.1.2 (by rintro rfl; exact hb.not_ge hu.2)
  obtain ⟨v,hv',he⟩ := hd u ⟨hl,hr⟩ hu.2
  apply hv'.not_ge
  apply ge_of_tendsto (he.tendsto_slope.mono_left (nhdsGT_le_nhdsNE u))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with t ht ht'
  change u < t at ht
  have hp : 0 < f t := lt_of_not_ge fun hh => ht.not_ge
    (hm (show t ∈ U from ⟨⟨hl.le.trans ht.le,ht'.le⟩,hh⟩))
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (le_trans hu.2 hp.le)) (sub_nonneg.mpr ht.le)

structure Rapid (f g : ℝ → ℝ) (a b e K M : ℝ) (p : ℕ) : Prop where
  pos : 0 < e
  arc : Arc f a b
  bound : ∀ x ∈ Icc a b, f x ∈ Icc 0 M
  above : ∀ x ∈ Icc a b, g x ≤ f x
  speed : ∀ x ∈ Ioo a b, K*(f x-g x)^p ≤ e*deriv f x

theorem Rapid.ceiling (h : Rapid f g a b e K M p) (hK : 0 < K)
    (hx : a ≤ x) (hy : x < y) (hb : y ≤ b) (ht : 0 < t)
    (hg : ∀ u ∈ Ioo x y, g u ≤ g x + t)
    (he : e * (M/(y-x)) < K*t^p) : f x < g x + 2*t := by
  have hi := Icc_subset_Icc hx hb
  have hu := Ioo_subset_Ioo hx hb
  obtain ⟨u,hm,hd⟩ := exists_deriv_eq_slope f hy (h.arc.continuous.mono hi)
    (fun z hz => (h.arc.derivative z (hu hz)).1.differentiableWithinAt)
  have hh := h.speed u (hu hm)
  rw [hd] at hh
  have hv := h.bound x (hi (left_mem_Icc.mpr hy.le))
  have hw := h.bound y (hi (right_mem_Icc.mpr hy.le))
  have hn := (sub_le_self (f y) hv.1).trans hw.2
  have hp := (hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hn (sub_nonneg.mpr hy.le)) h.pos.le)).trans_lt he
  have hl := h.arc.mono (hi (left_mem_Icc.mpr hy.le)) (hi (Ioo_subset_Icc_self hm)) hm.1
  by_contra! hc
  have ht' : t ≤ f u - g u := by linarith [hg u hm]
  exact hp.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' _) hK.le)

theorem rapid_limit {ε : ℕ → ℝ} (he : NullSeq ε) (hX : Tendsto X atTop (𝓝 c))
    (hK : 0 < K) (hf : ∀ᶠ i in atTop, Rapid (F i) g a (X i) (ε i) K M p)
    (hx : x ∈ Ico a c) (hg : ContinuousAt g x) :
    Tendsto (fun i => F i x) atTop (𝓝 (g x)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    filter_upwards [hf,hX.eventually (lt_mem_nhds hx.2)] with i hi hs
    exact hu.trans_le (hi.above _ ⟨hx.1,hs.le⟩)
  intro u hu
  let t := (u-g x)/2
  have ht : 0 < t := half_pos (sub_pos.mpr hu)
  have hv := hg.eventually (gt_mem_nhds (lt_add_of_pos_right (g x) ht))
  obtain ⟨l,r,hm,hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx.2 hm.2)
  have hn := (tendsto_nhds_of_tendsto_nhdsWithin he).mul_const (M/(y-x))
  rw [zero_mul] at hn
  filter_upwards [hf,hX.eventually (lt_mem_nhds (hy'.trans_le (min_le_left _ _))),
    hn.eventually (gt_mem_nhds (mul_pos hK (pow_pos ht p)))] with i hi hs hh
  have hg' (z) (hz : z ∈ Ioo x y) : g z ≤ g x + t := by
    have hz' : z ∈ Ioo l r :=
      ⟨hm.1.trans hz.1,hz.2.trans (hy'.trans_le (min_le_right _ _))⟩
    exact le_of_lt (hl hz')
  exact (hi.ceiling hK hx.1 hy hs.le ht hg' hh).trans_eq (by unfold t; ring)

end Graph
end ReturnLaws
