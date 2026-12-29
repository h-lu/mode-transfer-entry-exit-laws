module

public import Statement
public import Proofs.LateStatic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A strictly increasing parametrization up to the terminal section -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph

variable {a b c d e t u v w x y z K L M R : ℝ} {f g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
  {n p : ℕ} {X Y : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {H : ℕ → ℝ → ℝ → ℝ}

structure Arc (f : ℝ → ℝ) (a b : ℝ) : Prop where
  le : a ≤ b
  continuous : ContinuousOn f (Icc a b)
  derivative : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ 0 < deriv f x

def inverseAt (f : ℝ → ℝ) (a b z : ℝ) :=
  Classical.epsilon fun t => t ∈ Icc a b ∧ f t = z

namespace Arc
variable (h : Arc f a b)
include h

theorem mono : StrictMonoOn f (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous
  rw [interior_Icc]
  exact fun _ hx => (h.derivative _ hx).2

theorem ends : f a ≤ f b :=
  h.mono.monotoneOn (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h.le

theorem image (hx : x ∈ Icc a b) : f x ∈ Icc (f a) (f b) :=
  ⟨h.mono.monotoneOn (left_mem_Icc.mpr h.le) hx hx.1,
    h.mono.monotoneOn hx (right_mem_Icc.mpr h.le) hx.2⟩

theorem inverse (hx : x ∈ Icc (f a) (f b)) :
    inverseAt f a b x ∈ Icc a b ∧ f (inverseAt f a b x) = x :=
  Classical.epsilon_spec (intermediate_value_Icc h.le h.continuous hx)

theorem left (hx : x ∈ Icc a b) : inverseAt f a b (f x) = x :=
  h.mono.injOn (h.inverse (h.image hx)).1 hx (h.inverse (h.image hx)).2

theorem inverse_lt (hx : x ∈ Icc (f a) (f b)) (hy : y ∈ Icc a b) :
    inverseAt f a b x < y ↔ x < f y := by
  rw [← h.mono.lt_iff_lt (h.inverse hx).1 hy,(h.inverse hx).2]

theorem lt_inverse (hx : x ∈ Icc (f a) (f b)) (hy : y ∈ Icc a b) :
    y < inverseAt f a b x ↔ f y < x := by
  rw [← h.mono.lt_iff_lt hy (h.inverse hx).1,(h.inverse hx).2]

theorem inverse_continuous : ContinuousOn (inverseAt f a b) (Icc (f a) (f b)) := by
  intro x hx
  have hi := h.inverse hx
  apply tendsto_order.mpr
  constructor
  · intro y hy
    rcases le_or_gt a y with hl|hl
    · have hm : y ∈ Icc a b := ⟨hl,hy.le.trans hi.1.2⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ((h.lt_inverse hx hm).mp hy))]
        with z hz hz'
      exact (h.lt_inverse hz hm).mpr hz'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hl.trans_le (h.inverse hz).1.1
  intro y hy
  rcases le_or_gt y b with hl|hl
  · have hm : y ∈ Icc a b := ⟨hi.1.1.trans hy.le,hl⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ((h.inverse_lt hx hm).mp hy))]
      with z hz hz'
    exact (h.inverse_lt hz hm).mpr hz'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (h.inverse hz).1.2.trans_lt hl

theorem substitute (k : ℝ → ℝ → ℝ) :
    (∫ x in a..b, k x (f x) * deriv f x) =
      ∫ z in f a..f b, k (inverseAt f a b z) z := by
  let g := fun z => k (inverseAt f a b z) z
  have hc : ContinuousOn f (uIcc a b) := by rw [uIcc_of_le h.le]; exact h.continuous
  have he : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
    rw [min_eq_left h.le,max_eq_right h.le]
    exact fun _ hx => ⟨(h.derivative _ hx).1.hasDerivAt,(h.derivative _ hx).2.le⟩
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hc (fun _ hx => (he _ hx).1) (fun _ hx => (he _ hx).2)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.le]
  intro x hx
  simp only [g,Function.comp_apply,h.left hx]

end Arc
end Graph
end ReturnLaws
