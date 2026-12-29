module

public import Statement
public import Proofs.JetClose

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Passage to compact slow intervals and one-sided jets -/

open Asymptotics

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f f₁ : ℝ → ℝ → E} {g g₁ : ℝ → E} {p : ℝ → ℝ → F} {q : ℝ → F}
  {x a b : ℝ} {i j k : ℕ}

theorem compact_filter {ι Y : Type} [TopologicalSpace Y] {l : Filter ι}
    {s : Set Y} (hs : IsCompact s) {P : ι → Y → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ e in l, ∀ x ∈ s, P e x := by
  have hu (x) (hx : x ∈ s) : ∃ U ∈ 𝓝 x, ∀ᶠ e in l, ∀ y ∈ U, P e y := by
    obtain ⟨A,hA,U,hU,h'⟩ := mem_prod_iff.mp (h x hx)
    exact ⟨U,hU,mem_of_superset hA fun e he y hy => h' (a := (e,y)) ⟨he,hy⟩⟩
  choose! U hU h' using hu
  obtain ⟨t,ht,hc⟩ := hs.elim_nhds_subcover U hU
  filter_upwards [((t.eventually_all (p := fun x e => ∀ y ∈ U x, P e y)).mpr
    (fun x hx => h' x (ht x hx)))] with e he
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨hy,hxy⟩ := mem_iUnion.mp hy
  exact he _ hy _ hxy

theorem compact_tube {s : Set ℝ} (hs : IsCompact s) {P : ℝ → ℝ → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in tube x, P z.1 z.2) :
    Small fun e => ∀ x ∈ s, P e x := compact_filter hs h

/-- Uniformization of estimates monotone in the bound. -/
theorem compact_bound {s : Set ℝ} (hs : IsCompact s) {P : ℝ → ℝ → ℝ → Prop}
    (hm : ∀ c C e x, c ≤ C → 0 < e → P c e x → P C e x)
    (h : ∀ x ∈ s, ∃ c, ∀ᶠ z in tube x, P c z.1 z.2) :
    ∃ C > 0, Small fun e => ∀ x ∈ s, P C e x := by
  let l : Filter (ℝ × ℝ) := atTop ×ˢ (𝓝[>] (0:ℝ))
  have h' : ∀ᶠ p in l, ∀ x ∈ s, P p.1 p.2 x := by
    refine compact_filter hs (P := fun p : ℝ × ℝ => P p.1 p.2) ?_
    intro x hx
    obtain ⟨c,hc⟩ := h _ hx
    have ht : Tendsto (fun z : (ℝ × ℝ) × ℝ => (z.1.2,z.2)) (l ×ˢ 𝓝 x) (tube x) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [ht.eventually hc,ht.eventually (tube_pos x),
      ((eventually_ge_atTop c).prod_inl (𝓝[>] (0:ℝ))).prod_inl (𝓝 x)] with z hz he hc'
    exact hm _ _ _ _ hc' he hz
  exact ((eventually_gt_atTop (0:ℝ)).and h'.curry).exists


omit [NormedSpace ℝ E] in
theorem tube_bound {F : ℝ × ℝ → E} (h : F =O[tube x] (fun z => z.1)) :
    ∃ C > 0, ∀ᶠ z in tube x, ‖F z‖ ≤ C*z.1 := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hb.bound,tube_pos x] with z hz he
  simpa only [Real.norm_eq_abs,abs_of_pos he] using hz

theorem JetClose.bounds (h : JetClose j f g x) :
    ∃ C, ∀ᶠ z in tube x, ContDiffAt ℝ j (f z.1 - g) z.2 ∧
      ∀ i ≤ j, ‖iteratedDeriv i (f z.1 - g) z.2‖ ≤ C*z.1 := by
  have hi (i : Fin (j+1)) := tube_bound (h.error i (by omega))
  choose C _ hC using hi
  obtain ⟨K,hK⟩ := (finite_range C).bddAbove
  refine ⟨K,?_⟩
  filter_upwards [h.regular,(h.model.eventually (by simp)).prod_inr (𝓝[>] (0:ℝ)),
    eventually_all.mpr hC,tube_pos x] with z hz hy hc he
  refine ⟨hz.sub hy,?_⟩
  intro i hi'
  have hle : (i : ℕ∞ω) ≤ j := by exact_mod_cast hi'
  rw [iteratedDeriv_sub (hz.of_le hle) (hy.of_le hle)]
  exact (hc ⟨i,by omega⟩).trans
    (mul_le_mul_of_nonneg_right (hK (mem_range_self _)) he.le)

theorem jet_uniform (hab : a < b) (h : ∀ x ∈ Icc a b, JetClose j f g x) :
    ∃ C > 0, Small fun e => CBound j a b (C*e) (fun y => f e y - g y) := by
  obtain ⟨C,hC,hb⟩ := compact_bound (s := Icc a b) isCompact_Icc
    (P := fun C e y => ContDiffAt ℝ j (f e - g) y ∧
      ∀ i ≤ j, ‖iteratedDeriv i (f e - g) y‖ ≤ C*e)
    (fun _ _ _ _ hle he hh => ⟨hh.1,fun i hi =>
      (hh.2 i hi).trans (mul_le_mul_of_nonneg_right hle he.le)⟩)
    (fun y hy => (h _ hy).bounds)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with e he
  refine ⟨fun y hy => (he _ hy).1.contDiffWithinAt,?_⟩
  intro i hi y hy
  change ‖iteratedDerivWithin i (f e - g) (Icc a b) y‖ ≤ _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((he _ hy).1.of_le (by exact_mod_cast hi)) hy]
  exact (he _ hy).2 _ hi


theorem CBound.signed {M σ : ℝ} (h : CBound j a b M g)
    (hab : a < b) (hσ : |σ| = 1) : CBound j a b M (fun y => σ • g y) := by
  refine ⟨h.1.const_smul σ,?_⟩
  intro i hi y hy
  change ‖iteratedDerivWithin i (σ • g) (Icc a b) y‖ ≤ M
  rw [iteratedDerivWithin_const_smul hy (uniqueDiffOn_Icc hab) _
    ((h.1 y hy).of_le (by exact_mod_cast hi)),norm_smul,Real.norm_eq_abs,hσ,one_mul]
  exact h.2 i hi y hy

theorem cd_iterated {m : ℕ∞ω} (h : ContDiffAt ℝ (m+i) g x) :
    ContDiffAt ℝ m (iteratedDeriv i g) x := by
  induction i generalizing g with
  | zero => simpa using h
  | succ i ih =>
    rw [iteratedDeriv_succ']
    exact ih (cd_deriv h (by simp [add_assoc]))

theorem JetClose.bounded (h : JetClose j f g x) (hi : i ≤ j) :
    (fun z => iteratedDeriv i (f z.1) z.2) =O[tube x] (fun _ => (1:ℝ)) := by
  have hv : ContinuousAt (iteratedDeriv i g) x :=
    (cd_iterated (m := 0) (h.model.of_le (by simpa using hi))).continuousAt
  have ht : Tendsto (fun z => z.1) (tube x) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hh := ((h.error _ hi).trans_tendsto ht).add (hv.tendsto.comp tendsto_snd)
  simpa only [Function.comp_apply,sub_add_cancel] using hh.isBigO_one ℝ

theorem JetClose.zero {j : ℕ} (h : JetClose j f (fun _ => 0) x) (hi : i ≤ j) :
    (fun z => iteratedDeriv i (f z.1) z.2) =O[tube x] (fun z => z.1) := by
  simpa [iteratedDeriv_const] using h.error i hi

end ReturnLaws
