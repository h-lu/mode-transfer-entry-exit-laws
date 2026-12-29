module

public import Statement
public import Proofs.EntryMetric
public import Proofs.PerronSplit
public import Proofs.Comparison

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A compact strict transient test at every positive real time -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric Perron Lyapunov
variable {n : ℕ} {A : Op n} {u y v : Vec n} {K : Set (Op n × Vec n)} {a b t C d M δ η : ℝ}


def ray (A : Op n) (u : Vec n) (t : ℝ) : Vec n := semi A t u

theorem ray_cont (n : ℕ) :
    Continuous (fun p : (Op n × Vec n) × ℝ => ray p.1.1 p.1.2 p.2) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (Op n)
  exact (NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst.fst)).clm_apply
    continuous_fst.snd

theorem ray_deriv (A : Op n) (u : Vec n) (t : ℝ) :
    HasDerivAt (ray A u) (A (ray A u t)) t := by
  have h := (semi_deriv A t).clm_apply (hasDerivAt_const t u)
  rw [map_zero,add_zero,mul_apply_eq_comp] at h
  exact h

theorem uniform_strict {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F]
    {K : Set E} (hc : IsCompact K) {f : E × F → ℝ} (hf : Continuous f)
    (h : ∀ z ∈ K, f (z,0) < C) :
    ∃ r > 0, ∀ z ∈ K, ∀ p : F, ‖p‖ ≤ r → f (z,p) < C := by
  have hi : K ×ˢ {(0:F)} ⊆ {p | f p < C} := by
    rintro ⟨z,p⟩ ⟨hz,hp⟩
    obtain rfl : p = 0 := hp
    exact h _ hz
  obtain ⟨U,V,_,hv,hu,hz,hs⟩ := generalized_tube_lemma hc isCompact_singleton
    (isOpen_lt hf continuous_const) hi
  obtain ⟨r,hr,hu'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hz (mem_singleton 0)))
  exact ⟨r,hr,fun _ ha p hp => hs (show (_,p) ∈ U ×ˢ V from
    ⟨hu ha,hu' (mem_closedBall.mpr (by rwa [dist_zero_right]))⟩)⟩

theorem starting (hc : IsCompact K) (h : ∀ z ∈ K, ⟪z.2,z.1 z.2⟫ < 0) :
    ∃ a > 0, ∀ z ∈ K, ∀ t ∈ Icc 0 a, ∀ y v : Vec n,
      ‖y - ray z.1 z.2 t‖ ≤ a → ‖v - z.1 y‖ ≤ a → ⟪y,v⟫ < 0 := by
  let E := (Op n × Vec n) × ℝ × Vec n × Vec n
  let Y (p : E) := ray p.1.1 p.1.2 p.2.1 + p.2.2.1
  let f (p : E) := ⟪Y p,p.1.1 (Y p) + p.2.2.2⟫
  have hy : Continuous Y := ((ray_cont n).comp (continuous_fst.prodMk continuous_snd.fst)).add
    continuous_snd.snd.fst
  have hf : Continuous f := hy.inner ((continuous_fst.fst.clm_apply hy).add
    continuous_snd.snd.snd)
  have h₀ : ∀ z ∈ K, f (z,0) < 0 := by
    intro z hz
    simpa [f,Y,ray] using h z hz
  obtain ⟨a,ha,h'⟩ := uniform_strict hc hf h₀
  refine ⟨a,ha,fun z hz t ht y v hy hv => ?_⟩
  have hh := h' z hz (t,y - ray z.1 z.2 t,v - z.1 y)
    (by rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact max_le ht.2 (max_le hy hv))
  simpa only [f,Y,add_sub_cancel] using hh

theorem transient (hc : IsCompact K)
    (h : ∀ z ∈ K, ∀ t > 0, ‖ray z.1 z.2 t‖ < 1) (ha : 0 < a) (b : ℝ) :
    ∃ r > 0, ∀ z ∈ K, ∀ t ∈ Icc a b, ∀ y : Vec n, ‖y - ray z.1 z.2 t‖ ≤ r → ‖y‖ < 1 := by
  let f (p : ((Op n × Vec n) × ℝ) × Vec n) := ‖ray p.1.1.1 p.1.1.2 p.1.2 + p.2‖
  have hf : Continuous f := (((ray_cont n).comp continuous_fst).add continuous_snd).norm
  have h₀ : ∀ z ∈ K ×ˢ Icc a b, f (z,0) < 1 := fun _ hz => by
    simpa [f] using h _ hz.1 _ (ha.trans_le hz.2.1)
  obtain ⟨r,hr,h'⟩ := uniform_strict (hc.prod isCompact_Icc) hf h₀
  refine ⟨r,hr,fun z hz t ht y hy => ?_⟩
  simpa only [f,add_sub_cancel] using h' (z,t) ⟨hz,ht⟩ _ hy

theorem anti_norm {f : ℝ → Vec n}
    (h : ∀ t ∈ Icc 0 a, ∃ v, HasDerivAt f v t ∧ ⟪f t,v⟫ < 0) :
    StrictAntiOn (fun t => ‖f t‖) (Icc 0 a) := by
  have h' : StrictAntiOn (fun t => ‖f t‖ ^ 2) (Icc 0 a) := by
    apply strictAnti_of_slope
    intro t ht
    obtain ⟨v,hv,hi⟩ := h t ht
    exact ⟨_,hv.norm_sq.hasDerivWithinAt,mul_neg_of_pos_of_neg zero_lt_two hi⟩
  intro s hs t ht hst
  exact lt_of_not_ge fun hh => (h' hs ht hst).not_ge (pow_le_pow_left₀ (norm_nonneg _) hh 2)

theorem ray_error (h : Frozen (A - d • 1) M) (ht : 0 ≤ t) (hd : d ≤ 0)
    (hC : 0 ≤ C) {f : ℝ → Vec n} (h₀ : f 0 = u)
    (hh : ∀ s ∈ Icc 0 t, ∃ v, HasDerivAt f v s ∧ ‖v - A (f s)‖ ≤ C) :
    ‖f t - ray A u t‖ ≤ 2*(gain M*C) := by
  suffices ‖f t - ray A u t‖ ≤ response M 0 C * Real.exp (0*t) by
    simpa [response] using this
  apply h.weighted (f := fun s => f s - ray A u s) ht hd le_rfl hC (by simp [h₀,ray])
  intro s hs
  obtain ⟨v,hv,hw⟩ := hh s hs
  refine ⟨_,hv.sub (ray_deriv A u s),?_⟩
  rw [map_sub,sub_sub_sub_cancel_right,zero_mul,Real.exp_zero,mul_one]
  exact hw.trans (le_add_of_nonneg_left (mul_nonneg (tolerance_pos h.pos).le (norm_nonneg _)))

theorem exclude (hc : IsCompact K)
    (h : ∀ z ∈ K, ⟪z.2,z.1 z.2⟫ < 0)
    (hu : ∀ z ∈ K, ∀ t > 0, ‖ray z.1 z.2 t‖ < 1)
    (hunit : ∀ z ∈ K, ‖z.2‖ = 1) (M : ℝ) (b : ℝ) (hb : 0 < b) :
    ∃ η > 0, ∀ z ∈ K, ∀ d : ℝ, d ≤ 0 → Frozen (z.1 - d • 1) M →
    ∀ f : ℝ → Vec n, f 0 = z.2 →
      (∀ t ∈ Icc 0 b, ∃ v, HasDerivAt f v t ∧ ‖v - z.1 (f t)‖ ≤ η) →
      (∀ t ≥ b, ‖f t‖ < 1) →
      (∃ r > 0, StrictAntiOn (fun t => ‖f t‖) (Icc 0 r)) ∧ (∀ t > 0, ‖f t‖ < 1) := by
  obtain ⟨a,ha,h₁⟩ := starting hc h
  let c := min a b
  have hc' := lt_min ha hb
  obtain ⟨r,hr,h₂⟩ := transient hc hu hc' b
  obtain ⟨η,hη,hη',hs⟩ := (ScaleLimit.pos.and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and
      (ScaleLimit.mul_small (2*gain M) (lt_min ha hr)))).exists
  refine ⟨η,hη,fun z hz d hd hm f h₀ hf he => ?_⟩
  have herr (t) (ht : t ∈ Icc 0 b) : ‖f t - ray z.1 z.2 t‖ < min a r :=
    (ray_error hm ht.1 hd hη.le h₀ (fun _ hu => hf _ (Icc_subset_Icc_right ht.2 hu))).trans_lt
      (by rwa [← mul_assoc])
  have early : StrictAntiOn (fun t => ‖f t‖) (Icc 0 c) := by
    apply anti_norm
    intro t ht
    have ht' := Icc_subset_Icc_right (min_le_right a b) ht
    obtain ⟨v,hv,hw⟩ := hf t ht'
    exact ⟨v,hv,h₁ z hz t (Icc_subset_Icc_right (min_le_left a b) ht) _ _
      ((herr _ ht').le.trans (min_le_left _ _)) (hw.trans hη'.2.le)⟩
  refine ⟨⟨c,hc',early⟩,fun t ht => ?_⟩
  rcases le_total t c with ht'|ht'
  · rw [← hunit z hz,← h₀]
    exact early (left_mem_Icc.mpr hc'.le) ⟨ht.le,ht'⟩ ht
  rcases le_total b t with ht''|ht''
  · exact he _ ht''
  exact h₂ z hz t ⟨ht',ht''⟩ _ ((herr _ ⟨ht.le,ht''⟩).le.trans (min_le_right _ _))

end Layer
end ReturnLaws
