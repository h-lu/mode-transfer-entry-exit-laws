module

public import Statement
public import Proofs.ExteriorTangent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform local bounds for any orientation of the leading line -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Op n} {y : E} {z : ℝ → E} {d : ℝ}

structure Point (H : E → Op n) (y : E) (K : ℝ) : Prop where
  cont : ContinuousAt H y
  chart : ∃ φ, Good φ (H y) 0 ∧ FirstBounds (choose φ ∘ H) y K
  metric : StablePoint (stable ∘ H) y K

theorem first_mono {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : E → U}
    (hb : FirstBounds h y K) (hk : K ≤ M) : FirstBounds h y M :=
  ⟨hb.smooth,hb.norm.trans hk,hb.derivative.trans hk⟩

theorem Point.mono (h : Point H y K) (hk : K ≤ M) : Point H y M := by
  obtain ⟨φ,ht,hu⟩ := h.chart
  have hs := h.metric
  exact ⟨h.cont,⟨φ,ht,first_mono hu hk⟩,hs.stable,first_mono hs.bound hk,fun z =>
    (hs.lower z).trans (mul_le_mul_of_nonneg_right hk (nonnegative hs.stable z))⟩

theorem Point.leader (h : Point H y K) : Leader (H y) (absc (H y)) 0 := by
  obtain ⟨_,hg,_⟩ := h.chart
  exact hg.1

theorem point_near [ProperSpace E] (hd : ContDiffAt ℝ ∞ H y)
    (hl : Leader (H y) (absc (H y)) 0) :
    ∃ M : ℝ, ∀ᶠ u in 𝓝 y, Point H u M := by
  obtain ⟨φ,hφ⟩ := test_at hl
  have hc : IsCompact ({y} : Set E) := isCompact_singleton
  have hh := first_bounds (f := choose φ ∘ H) hc (by
    rintro x (rfl : x = y)
    exact hφ.local_choice.1.comp _ hd)
  have hb := stable_points (B := stable ∘ H) hc (by
    rintro x (rfl : x = y)
    exact ⟨(stable_cd hl).1.comp _ hd,(stable_cd hl).2⟩)
  obtain ⟨M,hm,hn⟩ := (hh.and hb).exists
  obtain ⟨r,hr,hp,hq⟩ := ((show Small fun r => 0 < r from self_mem_nhdsWithin).and (hm.and hn)).exists
  refine ⟨M,?_⟩
  filter_upwards [ball_mem_nhds y hr,hd.continuousAt.eventually (tested_near hφ),
    (hd.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with u hu ht hs
  exact ⟨hs.continuousAt,⟨φ,ht,(hp y rfl u hu).1⟩,hq y rfl u hu⟩

theorem Point.derivatives (hp : Section (H ∘ z) a b p) (hab : a < b) (ht : t ∈ Icc a b)
    (h : Point H (z t) K) (hk : 0 ≤ K) {v : E} (hz : HasDerivAt z v t) (hv : ‖v‖ ≤ d) :
    ‖(p t).l‖ ≤ K ∧ ‖deriv (right p) t‖ ≤ K*d ∧ ‖deriv (left p) t‖ ≤ K*d := by
  obtain ⟨φ,hg,hu⟩ := h.chart
  have hi := hu.deriv hz hv hk
  exact hp.bounds hab (h.cont.comp hz.continuousAt) ht hg hu.norm hi.1 hi.2

end Window
end ReturnLaws
