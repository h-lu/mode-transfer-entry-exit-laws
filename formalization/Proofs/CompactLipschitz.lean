module

public import Statement
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform estimates on balls about compact sets -/

open Metric

section
variable {E ι : Type} [PseudoMetricSpace E] {l : Filter ι} {K : Set E}

theorem compact_balls {P : ι → E → E → Prop} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, ∀ z ∈ U, P i y z) :
    ∀ᶠ i in l, Small fun r => ∀ x ∈ K, ∀ y ∈ ball x r, ∀ z ∈ ball x r, P i y z := by
  refine (compact_filter (l := l ×ˢ (𝓝[>] (0:ℝ))) hk
    (P := fun p x => ∀ y ∈ ball x p.2, ∀ z ∈ ball x p.2, P p.1 y z) ?_).curry
  intro x hx
  obtain ⟨U,hU,hh⟩ := h x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr))
  filter_upwards [(hh.prod_inl (𝓝[>] (0:ℝ))).prod_inl (𝓝 x),
    (hu.prod_inr l).prod_inl (𝓝 x), (show ∀ᶠ y in 𝓝 x, y ∈ ball x (r/2) from ball_mem_nhds _ (half_pos hr)).prod_inr (l ×ˢ 𝓝[>] (0:ℝ))] with p hp ht hx'
  have hb : ball p.2 p.1.2 ⊆ U := by
    intro y hy
    apply hs
    rw [mem_ball] at hy hx' ⊢
    exact (dist_triangle y p.2 x).trans_lt (by linarith only [hy,hx',ht])
  exact fun y hy z hz => hp y (hb hy) z (hb hz)
end


section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {f : E → F}

theorem compact_lipschitz (hk : IsCompact K) (h : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∀ᶠ C : ℝ in atTop, Small fun r => ∀ x ∈ K, ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      ‖f y - f z‖ ≤ C * ‖y-z‖ := by
  refine compact_balls (P := fun C y z => ‖f y - f z‖ ≤ C * ‖y-z‖) hk ?_
  intro x hx
  obtain ⟨L,U,hU,hL⟩ := (h x hx).exists_lipschitzOnWith
  refine ⟨U,hU,?_⟩
  filter_upwards [eventually_ge_atTop (L:ℝ)] with C hc y hy z hz
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (hL.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem compact_sup (hk : IsCompact K) (h : ∀ x ∈ K, ContinuousAt f x) :
    ∀ᶠ C : ℝ in atTop, Small fun r => ∀ x ∈ K, ∀ y ∈ ball x r, ‖f y‖ ≤ C := by
  have hu : ∀ᶠ C : ℝ in atTop, Small fun r => ∀ x ∈ K, ∀ y ∈ ball x r, ∀ _ ∈ ball x r,
      ‖f y‖ ≤ C := by
    refine compact_balls (P := fun C y _ => ‖f y‖ ≤ C) hk ?_
    intro x hx
    refine ⟨{y | ‖f y‖ < ‖f x‖+1},(h _ hx).norm.eventually (gt_mem_nhds
      (lt_add_one _)),?_⟩
    filter_upwards [eventually_ge_atTop (‖f x‖+1)] with C hc y hy _ _
    exact le_trans (le_of_lt hy) hc
  exact hu.mono fun _ hC => hC.mono fun _ hr x hx y hy => hr x hx y hy y hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem compact_cont (hk : IsCompact K) (h : ∀ x ∈ K, ContinuousAt f x) {d : ℝ}
    (hd : 0 < d) :
    Small fun r => ∀ x ∈ K, ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖f y - f z‖ < d := by
  have hu : ∀ᶠ _ : ℝ in atTop, Small fun r => ∀ x ∈ K, ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      ‖f y - f z‖ < d := by
    refine compact_balls (P := fun _ y z => ‖f y - f z‖ < d) hk ?_
    intro x hx
    refine ⟨_,(h x hx).preimage_mem_nhds (ball_mem_nhds _ (half_pos hd)),
      Eventually.of_forall fun _ y hy z hz => ?_⟩
    rw [← dist_eq_norm]
    have h₁ : dist (f y) (f x) < d/2 := hy
    have h₂ : dist (f z) (f x) < d/2 := hz
    linarith only [h₁,h₂,dist_triangle_right (f y) (f z) (f x)]
  exact hu.exists.choose_spec

end
end ReturnLaws
