module

public import Statement
public import Proofs.LateArc

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Convergence of inverse parametrizations including a terminal rise -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph

variable {a b c d e t u v w x y z K L M R : ℝ} {f g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
  {n p : ℕ} {X Y : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {H : ℕ → ℝ → ℝ → ℝ}

/-- The limit increases from zero on [b,c], then at c continues vertically to d. -/
structure ArcLimit (F : ℕ → ℝ → ℝ) (X : ℕ → ℝ) (a b c d : ℝ) (f : ℝ → ℝ) : Prop where
  left : a < b
  arc : Arc f b c
  zero : ∀ x ∈ Icc a b, f x = 0
  rise : f c < d
  moving : ∀ᶠ i in atTop, Arc (F i) a (X i) ∧ 0 < F i a
  stop : Tendsto X atTop (𝓝 c)
  final : Tendsto (fun i => F i (X i)) atTop (𝓝 d)
  before : ∀ x ∈ Ico a c, Tendsto (fun i => F i x) atTop (𝓝 (f x))

def stopAt (f : ℝ → ℝ) (b c z : ℝ) := inverseAt f b c (min z (f c))

namespace ArcLimit
variable (h : ArcLimit F X a b c d f)
include h

theorem base : f b = 0 := h.zero _ (right_mem_Icc.mpr h.left.le)
theorem nonneg : 0 ≤ f c := h.base.symm.trans_le h.arc.ends
theorem positive : 0 < d := h.nonneg.trans_lt h.rise

theorem start : Tendsto (fun i => F i a) atTop (𝓝 0) := by
  simpa only [h.zero _ (left_mem_Icc.mpr h.left.le)] using
    h.before a ⟨le_rfl,h.left.trans_le h.arc.le⟩

theorem mem (hz : z ∈ Ioo (0:ℝ) d) :
    ∀ᶠ i in atTop, z ∈ Icc (F i a) (F i (X i)) := by
  filter_upwards [h.start.eventually (gt_mem_nhds hz.1),h.final.eventually (lt_mem_nhds hz.2)]
    with i hi hj
  exact ⟨hi.le,hj.le⟩

theorem stopped (hz : 0 ≤ z) :
    stopAt f b c z ∈ Icc b c ∧ f (stopAt f b c z) = min z (f c) :=
  h.arc.inverse ⟨h.base.trans_le (le_min hz h.nonneg),min_le_right _ _⟩

theorem vertical (hz : f c ≤ z) : stopAt f b c z = c := by
  rw [stopAt,min_eq_right hz,h.arc.left (right_mem_Icc.mpr h.arc.le)]

theorem below (hz : 0 < z) (hx : a ≤ x) (hl : x < stopAt f b c z) : f x < z := by
  have hh := h.stopped hz.le
  rcases le_total x b with hb|hb
  · rw [h.zero x ⟨hx,hb⟩]; exact hz
  exact (h.arc.mono ⟨hb,hl.le.trans hh.1.2⟩ hh.1 hl).trans_le
    (hh.2.trans_le (min_le_left _ _))

theorem above (hz : 0 < z) (hx : x ≤ c) (hl : stopAt f b c z < x) : z < f x := by
  have hh := h.stopped hz.le
  have hi := h.arc.mono hh.1 ⟨hh.1.1.trans hl.le,hx⟩ hl
  rw [hh.2] at hi
  exact (min_lt_iff.mp hi).resolve_right
    ((h.arc.image ⟨hh.1.1.trans hl.le,hx⟩).2.not_gt)

theorem inverse_limit (hz : z ∈ Ioo (0:ℝ) d) :
    Tendsto (fun i => inverseAt (F i) a (X i) z) atTop (𝓝 (stopAt f b c z)) := by
  have hh := (h.stopped hz.1.le).1
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases le_or_gt a x with hl|hl
    · have hu := hx.trans_le hh.2
      have hv := h.before x ⟨hl,hu⟩
      filter_upwards [h.moving,h.mem hz,h.stop.eventually (lt_mem_nhds hu),
        hv.eventually (gt_mem_nhds (h.below hz.1 hl hx))] with i hi hm he hp
      exact (hi.1.lt_inverse hm ⟨hl,he.le⟩).mpr hp
    filter_upwards [h.moving,h.mem hz] with i hi hm
    exact hl.trans_le (hi.1.inverse hm).1.1
  intro x hx
  rcases lt_or_ge c x with hl|hl
  · filter_upwards [h.moving,h.mem hz,h.stop.eventually (gt_mem_nhds hl)] with i hi hm he
    exact (hi.1.inverse hm).1.2.trans_lt he
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  have hu := hy'.trans_le hl
  have ha := h.left.le.trans (hh.1.trans hy.le)
  have hv := h.before y ⟨ha,hu⟩
  filter_upwards [h.moving,h.mem hz,h.stop.eventually (lt_mem_nhds hu),
    hv.eventually (lt_mem_nhds (h.above hz.1 hu.le hy))] with i hi hm he hp
  exact ((hi.1.inverse_lt hm ⟨ha,he.le⟩).mpr hp).trans hy'

end ArcLimit
end Graph
end ReturnLaws
