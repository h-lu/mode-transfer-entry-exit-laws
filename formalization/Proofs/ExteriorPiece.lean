module

public import Statement
public import Proofs.ExteriorPropagate
public import Proofs.WindowFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform estimates for a complete regular piece -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

structure Plain (f : ℝ → Op n) (η a b C : ℝ) : Prop where
  choice : ∃ p, Section f a b p
  bound : OnPairs a b fun s t => ‖flow f η t s‖ ≤ C
  dual : ∀ p, Section f a b p → ‖(p a).l‖ ≤ C
  factor : ∀ p, Section f a b p → Factor (lineGain p a b) C
  action : ∀ p, Section f a b p → ‖flow f η b a - transport p b a‖ ≤ C*η

structure Stretch (f : ℝ → Op n) (a b K : ℝ) : Prop where
  span : a < b
  long : 1 ≤ K*(b-a)
  choice : ∃ p, Section f a b p
  controls : ∀ p, Section f a b p → ∃ g ν, Road f g p ν a b K

theorem Stretch.plain (h : Stretch f a b K) (he : Slow K η)
    (hc : 2*cost K ≤ C) (hk : K ≤ C) (hg : growthCap K ≤ C) (hd : endCost K ≤ C) :
    Plain f η a b C := by
  have ha := left_mem_Icc.mpr h.span.le
  have hb := right_mem_Icc.mpr h.span.le
  refine ⟨h.choice,?_,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := h.choice
    obtain ⟨g,ν,hr⟩ := h.controls p hp
    exact fun s hs t ht => (hr.flow_bound he s hs t ht).trans hc
  · intro p hp
    obtain ⟨g,ν,hr⟩ := h.controls p hp
    exact (hr.dual a ha).trans hk
  · intro p hp
    obtain ⟨g,ν,hr⟩ := h.controls p hp
    exact (Factor.exponential (hr.drift_range ha hb)).mono hg
  intro p hp
  obtain ⟨g,ν,hr⟩ := h.controls p hp
  exact (hr.transfer h.span he h.long).trans (mul_le_mul_of_nonneg_right hd he.pos.le)

theorem plain_uniform (K : ℝ) : ∀ᶠ C : ℝ in atTop, Small fun η =>
    ∀ (f : ℝ → Op n) (a b), Stretch f a b K → Plain f η a b C := by
  filter_upwards [eventually_ge_atTop (2*cost K),eventually_ge_atTop K,
    eventually_ge_atTop (growthCap K),eventually_ge_atTop (endCost K)] with C hc hk hg hd
  filter_upwards [slow K] with η he f a b h
  exact h.plain he hc hk hg hd

theorem stretch_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Op n} {z : ℝ → E} (hf : SmoothNear f (Icc a b))
    (hk : 1 ≤ K) (hab : a < b) (hl : 1 ≤ K*(b-a))
    (hs : ∀ x ∈ Icc a b, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ H (z x) = c • f x)
    (hc : ContinuousOn ν (Icc a b)) (hv : ∀ x ∈ Icc a b, 0 ≤ ν x ∧ ν x ≤ 2)
    (hi : OnPairs a b fun s t => (∫ x in s..t, ν x) ≤ K)
    (hz : ∀ x ∈ Icc a b, ∃ v, HasDerivAt z v x ∧ ‖v‖ ≤ 1 ∧ ‖v‖ ≤ ν x)
    (hh : ∀ x ∈ Icc a b, Point H (z x) K) : Stretch f a b K := by
  have hd (x) (hx : x ∈ Icc a b) : Leader (f x) (absc (f x)) 0 := by
    obtain ⟨c,hc,_,he⟩ := hs _ hx
    have hu := leader_scale (hh _ hx).leader (inv_pos.mpr hc)
    rw [he,inv_smul_smul₀ hc.ne'] at hu
    exact hu
  refine ⟨hab,hl,lift_section hf hab.le hd,?_⟩
  intro p hp
  have hu : Section (H ∘ z) a b p := hp.scale fun x hx => by
    obtain ⟨c,hc,_,he⟩ := hs x hx
    exact ⟨c,hc,he⟩
  have hm (x) (hx : x ∈ Icc a b) :
      ‖(p x).l‖ ≤ K ∧ ‖deriv (right p) x‖ ≤ K*ν x ∧ ‖deriv (left p) x‖ ≤ K*ν x := by
    obtain ⟨v,hv,_,hd⟩ := hz x hx
    exact (hh x hx).derivatives hu hab hx (zero_le_one.trans hk) hv hd
  have ht (x) (hx : x ∈ Icc a b) : ∃ v, HasDerivAt z v x ∧ ‖v‖ ≤ 1 := by
    obtain ⟨v,hv,hu,_⟩ := hz x hx
    exact ⟨v,hv,hu⟩
  exact ⟨H ∘ z,ν,hk,fun x hx => (hf.at_point hx).continuousAt.continuousWithinAt,hp,hs,
    control_curve (B := stable ∘ H) hk ht (fun x hx => (hh x hx).metric),hc,hv,hi,
    fun x hx => (hm x hx).1,fun x hx => (hm x hx).2.1,fun x hx => (hm x hx).2.2⟩

end Window
end ReturnLaws
