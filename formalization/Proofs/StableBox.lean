module

public import Statement
public import Proofs.GradeMiddle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform Lyapunov bounds for curves through a compact set of stable matrices -/

variable {n : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Op n} {a b d t K : ℝ} {p : ℝ → E} {S : Set E} {f : E → F} {B : E → Op n}

open Metric

theorem Below.near (hA : Below A 0) : ∀ᶠ D in 𝓝 A, Below D 0 := by
  by_cases hn : 0 < n
  · filter_upwards [(absc_continuous hn).continuousAt.eventually
      (gt_mem_nhds ((Below.iff_absc hn).mp hA))] with D hd
    exact (Below.iff_absc hn).mpr hd
  refine Eventually.of_forall fun D z hz => ?_
  exact False.elim (hn ((cp_card D) ▸ Multiset.card_pos_iff_exists_mem.mpr
    ⟨z,(cp_root _ _).mpr hz⟩))

theorem neighborhood_compact {E : Type} [MetricSpace E] {S : Set E} {P : E → Prop}
    (hs : IsCompact S) (hh : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y) :
    ∃ δ > 0, ∀ y ∈ cthickening δ S, P y := by
  obtain ⟨δ,hδ,hu⟩ := hs.exists_cthickening_subset_open
    (isOpen_interior (s := {y | P y})) (fun x hx => mem_interior_iff_mem_nhds.mpr (hh x hx))
  exact ⟨δ,hδ,fun _ hy => interior_subset (hu hy)⟩

theorem near_compact {E : Type} [MetricSpace E] {S : Set E} {P : E → Prop}
    (hs : IsCompact S) (hh : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y) :
    Small fun δ => ∀ x ∈ S, ∀ y ∈ ball x δ, P y := by
  obtain ⟨r,hr,hb⟩ := neighborhood_compact hs hh
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with δ hd x hx y hy
  exact hb _ (mem_cthickening_of_dist_le _ _ _ _ hx ((mem_ball.mp hy).trans hd).le)

structure FirstBounds (f : E → F) (y : E) (K : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 f y
  norm : ‖f y‖ ≤ K
  derivative : ‖fderiv ℝ f y‖ ≤ K

theorem first_bounds (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    ∀ᶠ K : ℝ in atTop, Small fun δ => ∀ x ∈ S, ∀ y ∈ ball x δ,
      FirstBounds f y K ∧ ‖f y-f x‖ ≤ K * ‖y-x‖ := by
  have hd (x) (hx : x ∈ S) : ContDiffAt ℝ 1 f x := (hf _ hx).of_le (by simp)
  have hu := near_compact (P := fun y => ContDiffAt ℝ 1 f y) hs
    (fun x hx => (hd _ hx).eventually (by simp))
  filter_upwards [compact_sup hs (f := f) (fun _ hx => (hd _ hx).continuousAt),
    compact_sup hs (f := fderiv ℝ f) (fun _ hx => (hd _ hx).continuousAt_fderiv (by simp)),
    compact_lipschitz hs hd] with K hb he hl
  filter_upwards [self_mem_nhdsWithin,hu,hb,he,hl] with δ hδ hu' hb' he' hl' x hx y hy
  exact ⟨⟨hu' x hx y hy,hb' x hx y hy,he' x hx y hy⟩,hl' x hx y hy _ (mem_ball_self hδ)⟩

theorem FirstBounds.deriv {v : E} (h : FirstBounds f (p t) K)
    (hp : HasDerivAt p v t) (hd : ‖v‖ ≤ d) (hk : 0 ≤ K) :
    DifferentiableAt ℝ (f ∘ p) t ∧ ‖deriv (f ∘ p) t‖ ≤ K*d := by
  have hu := (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp
  exact ⟨hu.differentiableAt, hu.deriv.symm ▸ (((fderiv ℝ f (p t)).le_opNorm v).trans
    (mul_le_mul h.derivative hd (norm_nonneg _) hk))⟩


namespace Lyapunov

structure StablePoint (B : E → Op n) (y : E) (K : ℝ) : Prop where
  stable : Below (B y) 0
  bound : FirstBounds (fun x => form (B x)) y K
  lower : ∀ w : Vec n, ‖w‖^2 ≤ K * energy (form (B y)) w

theorem stable_points [ProperSpace E] (hs : IsCompact S)
    (hb : ∀ x ∈ S, ContDiffAt ℝ ∞ B x ∧ Below (B x) 0) :
    ∀ᶠ K : ℝ in atTop, Small fun δ => ∀ x ∈ S, ∀ y ∈ ball x δ, StablePoint B y K := by
  have hh := fun x hx => ((hb x hx).2.near)
  have ht := fun x hx => ((hb x hx).1.continuousAt.eventually (hh x hx))
  obtain ⟨r,hr,hu⟩ := neighborhood_compact (P := fun y =>
    ContDiffAt ℝ 1 B y ∧ Below (B y) 0) hs
    (fun x hx => (((hb x hx).1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
      (by simp)).and (ht x hx))
  obtain ⟨L,_,hl⟩ := compact_frozen (hs.cthickening (r := r)) (B := B)
    (fun _ hy => (hu _ hy).1.continuousAt.continuousWithinAt) (fun _ hy => (hu _ hy).2)
  have hd := first_bounds (f := fun x => form (B x)) hs
    (fun x hx => (smooth (hb x hx).2).comp x (hb x hx).1)
  filter_upwards [hd,eventually_ge_atTop L] with K hk ht'
  filter_upwards [hk,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ hd' hδ x hx y hy
  have hy' := mem_cthickening_of_dist_le _ _ r _ hx ((mem_ball.mp hy).trans hδ).le
  exact ⟨(hu _ hy').2,(hd' x hx y hy).1,((hl y hy' 0 0).mono ht').lower 0 ⟨le_rfl,le_rfl⟩⟩

theorem control_curve (hk : 1 ≤ K) (hp : ∀ t ∈ Icc a b, ∃ v, HasDerivAt p v t ∧ ‖v‖ ≤ 1)
    (hb : ∀ t ∈ Icc a b, StablePoint B (p t) K) :
    Control (B ∘ p) a b K := by
  have hd (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ (metric (B ∘ p)) t ∧
      ‖deriv (metric (B ∘ p)) t‖ ≤ K := by
    obtain ⟨v,hv,hu⟩ := hp t ht
    have he := (hb t ht).bound.deriv hv hu (zero_le_one.trans hk)
    rw [mul_one] at he
    exact he
  exact ⟨hk,fun _ ht => (hb _ ht).stable,fun _ ht => (hd _ ht).1,
    fun _ ht => (hb _ ht).bound.norm,fun _ ht => (hd _ ht).2,fun _ ht => (hb _ ht).lower⟩

end Lyapunov
end ReturnLaws

