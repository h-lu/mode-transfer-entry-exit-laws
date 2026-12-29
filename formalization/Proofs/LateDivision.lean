module

public import Statement
public import Proofs.LateMoving

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The vertical integral and the correction along the nonzero branch -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}

structure Rates (G : Graph s) (S : Shot s) (V : Surface ℝ) (r T K : ℝ) : Prop where
  strip : G.Strip S r T
  vanish : ∀ x ∈ Icc S.D.P.b (S.D.X T), Vanishing S V r K x

theorem Shape.rates (h : G.Shape S r) (hv : ∀ᶠ x in 𝓝 S.D.P.b, Vanishing S V r K x) :
    Small fun T => G.Rates S V r T K := by
  filter_upwards [h.strips,near_right h.stage hv] with T hs hT
  exact ⟨hs,hT⟩

namespace Rates
variable (h : G.Rates S V r T K)
include h

theorem integral (hx : x ∈ Icc S.D.P.b (S.D.X T)) :
    IntervalIntegrable (G.divided S V x) volume (G.branch S x) (G.level S x) := by
  have hh := h.strip.column x hx
  have hi : Ioc (G.branch S x) (G.level S x) ⊆ Ioc 0 r :=
    Ioc_subset_Ioc hh.mem.1 (h.strip.levels _ hx).lt.le
  exact MovingInterval.bounded (h.strip.below _ hx).le
    (fun _ hz => (hh.continuous (h.vanish _ hx) (hi hz)).continuousWithinAt)
    (fun _ hz => hh.upper (h.vanish _ hx) (hi hz) hz.1.le)

theorem above (hx : x ∈ Icc S.D.P.b (S.D.X T)) (hm : m ∈ Ioc (G.branch S x) r) :
    ContinuousAt (fun z : Plane => G.divided S V z.1 z.2) (x,m) := by
  have ha := h.strip.column _ hx
  have hv := h.vanish _ hx
  have hi := h.strip.branch _ hx
  have hc := ((hv.smooth _ ha.mem).continuousAt.comp (x := (x,m))
    (f := fun z : Plane => (z.1,G.branch S z.1)) (continuousAt_fst.prodMk
      (hi.comp (f := Prod.fst) (x := (x,m)) continuousAt_fst)))
  have hb : m ∈ Icc (0:ℝ) r := ⟨ha.mem.1.trans hm.1.le,hm.2⟩
  have hd := (h.strip.field hx hb).continuousAt
  have he := (ha.above hm.2 hm.1).ne'
  apply (((hv.smooth _ hb).continuousAt.sub hc).div hd he).congr_of_eventuallyEq
  have hl : ContinuousAt (fun z : Plane => G.branch S z.1) (x,m) :=
    hi.comp (f := Prod.fst) (x := (x,m)) continuousAt_fst
  filter_upwards [hl.eventually_lt continuousAt_snd hm.1] with z hz
  rw [divided,ite_eq_right (fun hh => hz.ne' hh.1)]
  rfl

theorem U_continuous :
    ContinuousOn (fun x => G.U S V x (G.level S x)) (Icc S.D.P.b (S.D.X T)) := by
  intro x hx
  have hc := h.strip.column _ hx
  have hp := div_nonneg (h.vanish _ hx).pos.le (half_pos hc.pos).le
  apply MovingInterval.limit (L := G.branch S) (R := G.level S) (x := 0) (y := r)
    (F := G.divided S V) (f := G.divided S V x)
    (h.strip.branch _ hx).continuousWithinAt ((h.strip.level _ hx).continuousAt.continuousWithinAt)
    (h.strip.below _ hx).le hp
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hh := h.strip.column _ hy
    have hi := Ioc_subset_Ioc hh.mem.1 (h.strip.levels _ hy).lt.le
    exact ⟨(h.strip.below _ hy).le,hi,h.integral hy,fun z hz =>
      hh.upper (h.vanish _ hy) (hi hz) hz.1.le⟩
  intro z hz
  have hh := h.above hx (show z ∈ Ioc (G.branch S x) r from
    ⟨hz.1,hz.2.le.trans (h.strip.levels _ hx).lt.le⟩)
  exact (hh.comp (f := fun y => (y,z)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

theorem at_root (hx : x ∈ Ioc S.D.P.b (S.D.X T)) :
    ContinuousAt (fun y => G.divided S V y (G.branch S y)) x := by
  have hi := Ioc_subset_Icc_self hx
  have hu := h.strip.column _ hi
  have hp := h.strip.positive _ hx
  have hc := h.strip.branch _ hi
  have hd := (v_smooth (j := 1) ((h.vanish _ hi).smooth _ hu.mem)).continuousAt
  apply ((hd.comp (x := x) (f := fun y => (y,G.branch S y)) (continuousAt_id.prodMk hc)).div
    (h.strip.unstable _ hi) (hu.rate_pos hp).ne').congr_of_eventuallyEq
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
  exact Column.ratio V hy

theorem along_integrable :
    IntervalIntegrable (G.along S V) volume S.D.P.b (S.D.X T) := by
  have hX : ContinuousOn (fun x => first V x (G.branch S x)) (Icc S.D.P.b (S.D.X T)) :=
    fun x hx => (((h.vanish _ hx).lead _ (h.strip.column _ hx).mem).continuousAt.comp
      (x := x) (f := fun y => (y,G.branch S y)) (continuousAt_id.prodMk
        (h.strip.branch _ hx))).continuousWithinAt
  have hY : ContinuousOn (fun x => first (G.f S) x (G.branch S x)) (Icc S.D.P.b (S.D.X T)) :=
    fun x hx => ((h.strip.first_f x hx).comp
      (x := x) (f := fun y => (y,G.branch S y)) (continuousAt_id.prodMk
        (h.strip.branch _ hx))).continuousWithinAt
  have hh := h.strip.right.le
  have hD := h.strip.integral.sub (hY.intervalIntegrable_of_Icc hh)
  have hb (x) (hx : x ∈ Ioc S.D.P.b (S.D.X T)) :
      |G.divided S V x (G.branch S x)| ≤ K / (S.D.c/2) := by
    have hi := Ioc_subset_Icc_self hx
    have hu := h.strip.column x hi
    exact hu.upper (h.vanish x hi) ⟨h.strip.positive x hx,hu.mem.2⟩ le_rfl
  exact (hX.intervalIntegrable_of_Icc hh).add (MovingInterval.product hh
    (fun _ hx => (h.at_root hx).continuousWithinAt) hb hD)

theorem L_continuous : ContinuousOn (G.L S V) (Icc 0 T) := by
  have hh := intervalIntegral.continuousOn_primitive_interval' h.along_integrable left_mem_uIcc
  rw [uIcc_of_le h.strip.right.le] at hh
  exact (h.U_continuous.add hh).comp h.strip.X_cont fun _ ht => h.strip.coord ht

theorem division : G.Division S V T := by
  refine ⟨h.along_integrable,h.L_continuous,?_⟩
  intro x hx
  have hc := h.strip.column x hx
  exact ⟨h.integral hx,fun ht => hc.continuous_root (h.vanish _ hx)
    (h.strip.positive _ ⟨ht,hx.2⟩),fun z hz =>
      hc.above (hz.2.trans (h.strip.levels _ hx).lt.le) hz.1⟩

end Rates
end Graph
end ReturnLaws
