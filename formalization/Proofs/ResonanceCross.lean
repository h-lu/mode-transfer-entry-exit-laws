module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Strictly decreasing selections from successive phase crossings -/

set_option synthInstance.maxHeartbeats 180000

namespace Resonant
open scoped Real
variable {A B D f : ℝ → ℝ} {r c : ℝ}

def Peaks (D : ℝ → ℝ) := ∀ r > 0, (∃ e ∈ Ioo 0 r, D e = 2) ∧ ∃ e ∈ Ioo 0 r, D e = -2

theorem peaks_of_divergence (hd : Tendsto f (𝓝[>] 0) atTop)
    (hc : Small fun e => ContinuousAt f e) :
    Peaks (fun e => 2 * Real.cos (f e)) := by
  intro r hr
  obtain ⟨s,hs,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  let u := min r s
  have hu : 0 < u := lt_min hr hs
  have h₀ : u/2 ∈ Ioo 0 u := ⟨half_pos hu,half_lt_self hu⟩
  have h₁ : Ioo 0 u ⊆ Ioo 0 r := Ioo_subset_Ioo_right (min_le_left ..)
  have h₂ : ContinuousOn f (Ioo 0 u) := fun _ he =>
    (show ContinuousAt f _ from hh (Ioo_subset_Ioo_right (min_le_right r s) he)).continuousWithinAt
  have hv := isPreconnected_Ioo.intermediate_value_Ici h₀
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hu)) h₂ hd
  have hp := Real.pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (f (u/2)/(2*Real.pi))
  have ht := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
  obtain ⟨x,hx,hx'⟩ := hv (mem_Ici.mpr ht.le)
  obtain ⟨y,hy,hy'⟩ := hv (mem_Ici.mpr (ht.le.trans (le_add_of_nonneg_right hp.le)))
  exact ⟨⟨x,h₁ hx,by dsimp only; rw [hx',Real.cos_nat_mul_two_pi,mul_one]⟩,
    ⟨y,h₁ hy,by dsimp only; rw [hy',Real.cos_add_pi,Real.cos_nat_mul_two_pi]; norm_num⟩⟩

theorem select {P : ℝ → Prop} (h : ∀ r > 0, ∃ e ∈ Ioo 0 r, P e) :
    ∃ e, Decreasing e ∧ ∀ j, P (e j) := by
  let S := {x : ℝ | 0 < x ∧ P x}
  have hs : IsGLB S 0 := by
    refine ⟨fun _ hx => hx.1.le,?_⟩
    intro r hr
    by_contra! hn
    obtain ⟨e,he,hp⟩ := h r hn
    exact he.2.not_ge (hr (show e ∈ S from ⟨he.1,hp⟩))
  obtain ⟨x,hx,hp⟩ := h 1 one_pos
  obtain ⟨e,he,ht,hv,hu⟩ := hs.exists_seq_strictAnti_tendsto_of_notMem (fun h => h.1.false)
    ⟨x,hx.1,hp⟩
  exact ⟨e,⟨he,ht,tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall ht⟩⟩,fun j => (hu j).2⟩

theorem Peaks.cross (h : Peaks D) (hc : c ≠ 0)
    (ha : Small fun e => ContinuousAt A e) (hb : Small fun e => ContinuousAt B e)
    (hs : Small fun e => |D e| = 2 → 0 < (A e-B e) * (c*D e))
    {P : ℝ → Prop} (hp : Small P) :
    ∃ e, Decreasing e ∧ ∀ j, P (e j) ∧ A (e j) = B (e j) := by
  apply select (P := fun t => P t ∧ A t = B t)
  intro r hr
  obtain ⟨s,h₀,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ha.and (hb.and (hs.and (hp.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr))))))
  obtain ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := h s h₀
  have hf : ContinuousOn A (Ioo 0 s) := fun _ he => (ht he).1.continuousWithinAt
  have hg : ContinuousOn B (Ioo 0 s) := fun _ he => (ht he).2.1.continuousWithinAt
  have hu := (ht hx).2.2.1 (by rw [h₁]; norm_num)
  have hv := (ht hy).2.2.1 (by rw [h₂]; norm_num)
  rw [h₁] at hu
  rw [h₂] at hv
  have hh : ∃ e ∈ Ioo 0 s, A e = B e := by
    rcases lt_or_gt_of_ne hc with hn|hn
    · exact isPreconnected_Ioo.intermediate_value₂ hx hy hf hg
        (sub_nonpos.mp (nonpos_of_mul_nonneg_left hu.le (mul_neg_of_neg_of_pos hn two_pos)))
        (sub_nonneg.mp (nonneg_of_mul_nonneg_left hv.le (mul_pos_of_neg_of_neg hn (by norm_num))))
    exact isPreconnected_Ioo.intermediate_value₂ hy hx hf hg
      (sub_nonpos.mp (nonpos_of_mul_nonneg_left hv.le (mul_neg_of_pos_of_neg hn (by norm_num))))
      (sub_nonneg.mp (nonneg_of_mul_nonneg_left hu.le (mul_pos hn two_pos)))
  obtain ⟨e,he,hh⟩ := hh
  exact ⟨e,(ht he).2.2.2.2,(ht he).2.2.2.1,hh⟩

end Resonant
end ReturnLaws
