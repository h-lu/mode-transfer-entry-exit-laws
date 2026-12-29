module

public import Statement
public import Proofs.PerronWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Linear response on the half-line of reversed time -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}
variable {H : Split n} {f g : ℝ → Vec n}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Load (f : ℝ → Vec n) (ν D : ℝ) : Prop where
  nonneg : 0 ≤ D
  cont : ContinuousOn f (Ici 0)
  bound : ∀ t ≥ 0, ‖f t‖ ≤ D * Real.exp (ν*t)

theorem Load.of_bounded (hν : 0 < ν) (hd : 0 ≤ D) (hc : ContinuousOn f (Ici 0))
    (hb : ∀ t ≥ 0, ‖f t‖ ≤ D) : Load f ν D :=
  ⟨hd,hc,fun _ ht => (hb _ ht).trans (le_mul_of_one_le_right hd
    (Real.one_le_exp_iff.mpr (mul_nonneg hν.le ht)))⟩

theorem Load.shift (h : Load f ν D) (ht : 0 ≤ t) :
    Load (fun s => f (s+t)) ν (D * Real.exp (ν*t)) := by
  refine ⟨mul_nonneg h.nonneg (Real.exp_pos _).le,h.cont.comp
    (continuous_id'.continuousOn.add continuousOn_const) (fun _ hs => add_nonneg hs ht),?_⟩
  intro s hs
  rw [mul_assoc,← Real.exp_add,← mul_add,add_comm t s]
  exact h.bound _ (add_nonneg hs ht)

namespace Split

def past (H : Split n) (f : ℝ → Vec n) (t : ℝ) : Vec n :=
  ∫ s in Ioi 0, H.green t s (f s)

theorem response_meas (H : Split n) (t : ℝ) (hc : ContinuousOn f (Ici 0)) :
    AEStronglyMeasurable (fun s => H.green t s (f s)) (volume.restrict (Ioi 0)) :=
  (show Continuous (fun z : Op n × Vec n => z.1 z.2) from continuous_fst.clm_apply
    continuous_snd).comp_aestronglyMeasurable ((H.green_meas t).aestronglyMeasurable.prodMk
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))

namespace Margin
variable (h : H.Margin k ν C)
include h

theorem large_pos : 0 < C := one_pos.trans_le h.large
theorem gain_pos : 0 < gain ν C := div_pos (mul_pos (by norm_num) h.large_pos) h.pos

theorem integrable (hf : Load f ν D) (t : ℝ) :
    IntegrableOn (fun s => H.green t s (f s)) (Ioi 0) :=
  (major_integral h.pos h.large_pos.le hf.nonneg 0 t).1.mono'
    (H.response_meas _ hf.cont) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      apply (H.green t s).le_opNorm (f s) |>.trans
      apply le_trans (mul_le_mul_of_nonneg_left (hf.bound s hs.le) (norm_nonneg _))
      simpa only [wzero] using h.majorize (Nat.zero_le k) hf.nonneg t s)

theorem estimate (hf : Load f ν D) (t : ℝ) :
    ‖H.past f t‖ ≤ gain ν C * D * Real.exp (ν*t) := by
  have hh := major_integral h.pos h.large_pos.le hf.nonneg 0 t
  rw [← wzero ν t]
  apply le_trans _ hh.2
  apply norm_integral_le_of_norm_le hh.1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  apply ((H.green t s).le_opNorm (f s)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (hf.bound s hs.le) (norm_nonneg _))
  simpa only [wzero] using h.majorize (Nat.zero_le k) hf.nonneg t s

theorem sub (hf : Load f ν D) (hg : Load g ν M) (t : ℝ) :
    H.past f t - H.past g t = H.past (fun s => f s - g s) t := by
  simp only [past,map_sub,integral_sub (h.integrable hf t) (h.integrable hg t)]


theorem smooth {p : ℝ → E → Vec n} {J : ℕ → ℝ}
    (hc : ∀ x, ContinuousOn (fun t => p t x) (Ici 0))
    (hd : ∀ t ≥ 0, ContDiff ℝ k (p t))
    (hj : ∀ j ≤ k, 0 ≤ J j)
    (hb : ∀ j ≤ k, ∀ t ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j (p t) x‖ ≤ J j * weight ν j t)
    (t : ℝ) :
    ContDiff ℝ k (fun x => H.past (fun s => p s x) t) ∧ ∀ j ≤ k, ∀ x,
      ‖iteratedFDeriv ℝ j (fun x => H.past (fun s => p s x) t) x‖ ≤ gain ν C * J j * weight ν j t := by
  have hi j (hj' : j ≤ k) := major_integral h.pos h.large_pos.le (hj _ hj') j t
  have hh : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => le_of_lt hs
  obtain ⟨hf,hb'⟩ := SmoothLimit.smooth_integral (k := k)
    (μ := volume.restrict (Ioi 0)) (p := fun s => H.green t s ∘ p s)
    (B := fun j => major ν C (J j) j t)
    (fun x => H.response_meas t (hc x))
    (hh.mono fun s hs => (H.green t s).contDiff.comp (hd s hs))
    (fun j h' => hh.mono fun s hs x => ((H.green t s).norm_iteratedFDeriv_comp_left
      (hd s hs).contDiffAt (by exact_mod_cast h')).trans
        ((mul_le_mul_of_nonneg_left (hb j h' s hs x) (norm_nonneg _)).trans
          (h.majorize h' (hj j h') _ _))) (fun j h' => (hi j h').1)
  exact ⟨hf,fun j h' x => (hb' j h' x).trans (hi j h').2⟩

theorem stable_integrable (hf : Load f ν D) :
    IntegrableOn (fun s => H.kernel s (f s)) (Ioi 0) := by
  apply (h.integrable hf 0).congr_fun _ measurableSet_Ioi
  intro s hs
  dsimp only
  rw [green,ite_eq_right (not_le.mpr (show 0 < s from hs)),sub_zero]

theorem past_parts (hf : Load f ν D) (ht : 0 ≤ t) :
    H.past f t = -H.P (∫ s in (0:ℝ)..t, f s) +
      ∫ s in Ioi t, H.kernel (s-t) (f s) := by
  have hi := h.integrable hf t
  have ha : Disjoint (Ioc (0:ℝ) t) (Ioi t) := disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_gt h₂
  have hb : IntervalIntegrable f volume 0 t := (hf.cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [past,← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union ha measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi ht)),
    intervalIntegral.integral_of_le ht,← H.P.integral_comp_comm (hb.1),← integral_neg]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [green,ite_eq_left hs.2,neg_apply]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [green,ite_eq_right (not_le.mpr hs)]


theorem past_kernel (hf : Load f ν D) (ht : 0 ≤ t) :
    H.past f t = -H.P (∫ s in (0:ℝ)..t, f s) +
      semi H.block (-t) (∫ s in Ioi t, H.kernel s (f s)) := by
  rw [h.past_parts hf ht,← (semi H.block (-t)).integral_comp_comm
    ((h.stable_integrable hf).mono_set (Ioi_subset_Ioi ht))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [sub_eq_neg_add,H.kernel_add,mul_apply_eq_comp]

theorem center (hf : Load f ν D) (ht : 0 ≤ t) :
    H.w (H.past f t) = -H.w (∫ s in (0:ℝ)..t, f s) := by
  have hi : IntegrableOn (fun s => H.kernel (s-t) (f s)) (Ioi t) := by
    apply ((h.integrable hf t).mono_set (Ioi_subset_Ioi ht)).congr_fun _ measurableSet_Ioi
    intro s hs
    dsimp only
    rw [green,ite_eq_right (not_le.mpr hs)]
  rw [h.past_parts hf ht,map_add,map_neg,project,map_smul,wv,smul_eq_mul,mul_one,
    ← H.w.integral_comp_comm hi]
  simp [kernel_zero_w]

theorem shift (hf : Load f ν D) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    H.past f (t+s) = H.P (H.past f s) + H.past (fun u => f (u+s)) t := by
  have hi : IntervalIntegrable f volume 0 s :=
    (hf.cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
  have hj : IntervalIntegrable f volume s (t+s) :=
    (hf.cont.mono (fun _ hx => hs.trans hx.1 : Icc s (t+s) ⊆ Ici 0)).intervalIntegrable_of_Icc
      (le_add_of_nonneg_left ht)
  have he : (∫ u in Ioi t, H.kernel (u-t) (f (u+s))) =
      ∫ u in Ioi (t+s), H.kernel (u-(t+s)) (f u) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self ((Ioi (t+s)).indicator (fun u => H.kernel (u-(t+s)) (f u))) s]
    congr 1
    ext u
    simp only [indicator,mem_Ioi,add_lt_add_iff_right,add_sub_add_right_eq_sub]
  rw [h.past_parts hf (add_nonneg ht hs),h.past_parts (hf.shift hs) ht,
    intervalIntegral.integral_comp_add_right,zero_add,he,H.project (H.past f s),h.center hf hs,
    ← intervalIntegral.integral_add_adjacent_intervals hi hj,map_add,neg_smul,← project]
  abel

end Margin
end Split
end Perron
end ReturnLaws
