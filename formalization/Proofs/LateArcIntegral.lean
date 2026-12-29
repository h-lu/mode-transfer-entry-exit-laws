module

public import Statement
public import Proofs.LateArcLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Splitting the limiting integral at the end of the branch -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph

variable {a b c d e t u v w x y z K L M R : ℝ} {f g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
  {n p : ℕ} {X Y : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {H : ℕ → ℝ → ℝ → ℝ}

def ControlledAt (k : ℝ → ℝ → ℝ) (K x z : ℝ) : Prop :=
  ContinuousAt (Function.uncurry k) (x,z) ∧ |k x z| ≤ K

theorem Arc.inverted (h : Arc f a b)
    (hk : ∀ x ∈ Icc a b, ControlledAt k K x (f x)) :
    IntervalIntegrable (fun z => k (inverseAt f a b z) z) volume (f a) (f b) ∧
      ∀ z ∈ Ioc (f a) (f b), |k (inverseAt f a b z) z| ≤ K := by
  have hp (z) (hz : z ∈ Ioc (f a) (f b)) : ControlledAt k K (inverseAt f a b z) z := by
    have hh := h.inverse (Ioc_subset_Icc_self hz)
    have hv := hk _ hh.1
    rwa [hh.2] at hv
  have hb := fun z hz => (hp z hz).2
  refine ⟨MovingInterval.bounded h.ends ?_ hb,hb⟩
  intro z hz
  exact (hp z hz).1.tendsto.comp
    (((h.inverse_continuous.mono Ioc_subset_Icc_self) z hz).prodMk_nhds continuousWithinAt_id)

namespace ArcLimit
variable (h : ArcLimit F X a b c d f)
include h

theorem stop_cont : ContinuousOn (stopAt f b c) (Icc 0 d) := by
  apply h.arc.inverse_continuous.comp
    (f := fun z => min z (f c)) (continuous_id.min continuous_const).continuousOn
  exact fun z hz => ⟨h.base.trans_le (le_min hz.1 h.nonneg),min_le_right _ _⟩

theorem split (hl : ∀ z ∈ Ioc (0:ℝ) d, ControlledAt k K (stopAt f b c z) z) :
    (∫ z in (0:ℝ)..d, k (stopAt f b c z) z) =
      (∫ x in b..c, k x (f x)*deriv f x) + ∫ z in f c..d, k c z := by
  let g := fun z => k (stopAt f b c z) z
  have hi : IntervalIntegrable g volume 0 d := by
    apply MovingInterval.bounded h.positive.le _ (fun _ hz => (hl _ hz).2)
    intro z hz
    exact (hl _ hz).1.tendsto.comp
      (((h.stop_cont.mono Ioc_subset_Icc_self) z hz).prodMk_nhds continuousWithinAt_id)
  have h₁ : IntervalIntegrable g volume 0 (f c) := by
    apply hi.mono_set
    rw [uIcc_of_le h.nonneg,uIcc_of_le h.positive.le]
    exact Icc_subset_Icc_right h.rise.le
  have h₂ : IntervalIntegrable g volume (f c) d := by
    apply hi.mono_set
    rw [uIcc_of_le h.rise.le,uIcc_of_le h.positive.le]
    exact Icc_subset_Icc_left h.nonneg
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,h.arc.substitute k,h.base]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.nonneg]
    intro z hz
    simp only [g,stopAt,min_eq_left hz.2]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.rise.le]
  intro z hz
  simp only [g,h.vertical hz.1]

theorem integral (hK : 0 ≤ K)
    (hm : ∀ᶠ i in atTop, ∀ x ∈ Icc a (X i), ControlledAt k K x (F i x))
    (hl : ∀ z ∈ Ioc (0:ℝ) d, ControlledAt k K (stopAt f b c z) z) :
    Tendsto (fun i => ∫ x in a..X i, k x (F i x) * deriv (F i) x) atTop
      (𝓝 ((∫ x in b..c, k x (f x)*deriv f x) + ∫ z in f c..d, k c z)) := by
  let W := fun i z => k (inverseAt (F i) a (X i) z) z
  rw [← h.split hl]
  have hv : Tendsto (fun i => ∫ z in F i a..F i (X i), W i z) atTop
      (𝓝 (∫ z in (0:ℝ)..d, k (stopAt f b c z) z)) := by
    apply MovingInterval.limit (x := 0) (y := d+1) (F := W) h.start h.final h.positive.le hK
    · filter_upwards [hm,h.moving,h.final.eventually (gt_mem_nhds (lt_add_one d))]
        with i hi hu he
      exact ⟨hu.1.ends,Ioc_subset_Ioc hu.2.le he.le,hu.1.inverted hi⟩
    intro z hz
    exact (hl _ (Ioo_subset_Ioc_self hz)).1.tendsto.comp
      ((h.inverse_limit hz).prodMk_nhds tendsto_const_nhds)
  apply hv.congr'
  filter_upwards [h.moving] with i hi
  exact (hi.1.substitute k).symm

end ArcLimit
end Graph
end ReturnLaws
