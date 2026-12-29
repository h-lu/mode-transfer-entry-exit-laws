module

public import Statement
public import Proofs.ShotSlope

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Closing the two complementary bounds by first contact -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback

theorem Sharp.mono (h : S.Sharp e d x C) (hle : C ≤ K) : S.Sharp e d x K :=
  ⟨h.m,h.j,h.col.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg h.m.le _)),
    h.vari.trans (mul_le_mul_of_nonneg_right hle (mul_nonneg (pow_nonneg h.m.le _) h.j.le))⟩

theorem Narrow.thicker {p : ℕ} (h : Narrow p δ r K L H) (hL : 1 ≤ L) :
    H ≤ thickness K L H p := by
  have hh := h.initial
  have hf := forcing_pos (zero_lt_one.trans_le h.large) p
  unfold thickness response
  linarith only [hh,mul_le_mul_of_nonneg_right hL hh,
    mul_pos (gain_pos h.metric) hf]

def gap (S : Shot s) (e d x : ℝ) :=
  min (S.m e d x - ‖S.z e d x‖) (S.j e d x - ‖S.z₁ e d x‖)

theorem gap_nonneg : 0 ≤ S.gap e d x ↔ S.Loose e d x := by
  rw [gap,le_min_iff,sub_nonneg,sub_nonneg]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.col,h.vari⟩⟩

theorem Sharp.gap_pos (h : S.Sharp e d x (thickness K L H S.D.p))
    (hs : S.Station e d x r K L) (hn : Narrow S.D.p S.δ r K L H) : 0 < S.gap e d x := by
  have ht := thickness_pos hs.box.pos hn.metric hn.initial S.D.p
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.m.le hs.ceiling S.D.p)
    ht.le).trans hn.thin
  rw [gap,lt_min_iff,sub_pos,sub_pos]
  constructor
  · apply h.col.trans_lt
    rw [pow_succ,← mul_assoc]
    exact mul_lt_of_lt_one_left h.m (hh.trans_lt (by norm_num))
  apply h.vari.trans_lt
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left h.j (hh.trans_lt (by norm_num))

structure Segment (S : Shot s) (a b e d r K L H : ℝ) : Prop where
  thin : Narrow S.D.p S.δ r K L H
  metric : Ready S.D.fixed a b e L
  start : S.Sharp e d a H
  station : ∀ x ∈ Icc a b, S.Station e d x r K L

namespace Segment
variable (h : S.Segment a b e d r K L H)
include h

theorem sub (ht : t ≤ b) : S.Segment a t e d r K L H :=
  ⟨h.thin,h.metric.sub (Icc_subset_Icc_right ht),h.start,
    fun _ hx => h.station _ (Icc_subset_Icc_right ht hx)⟩

theorem cont : ContinuousOn (S.gap e d) (Icc a b) := by
  intro x hx
  have ha := (h.station _ hx).axes
  exact ((ha.m_deriv.continuousAt.sub ha.z_deriv.continuousAt.norm).min
    (ha.j_deriv.continuousAt.sub ha.z₁_deriv.continuousAt.norm)).mono_left nhdsWithin_le_nhds

theorem driven : Driven S.D.fixed (S.D.P.damper e) (S.z e d)
    (fun x => S.D.P.proj e x (S.source e d x)) a b e L :=
  ⟨fun _ hx => (h.station _ hx).axes.z_deriv.hasDerivWithinAt,
    fun _ hx => (h.station _ hx).box.near⟩

theorem driven₁ : Driven S.D.fixed (S.D.P.damper e) (S.z₁ e d)
    (fun x => S.D.P.proj e x (S.tangentSource e d x)) a b e L :=
  ⟨fun _ hx => (h.station _ hx).axes.z₁_deriv.hasDerivWithinAt,
    fun _ hx => (h.station _ hx).box.near⟩


theorem improve (hg : ∀ t ∈ Icc a b, S.Loose e d t) (hx : x ∈ Icc a b) :
    S.Sharp e d x (thickness K L H S.D.p) := by
  have he := h.metric.2.1
  have hm (t) (ht : t ∈ Icc a b) := (hg _ ht).m_slow (h.station _ ht) h.thin
  have hj (t) (ht : t ∈ Icc a b) := (hg _ ht).j_slow (h.station _ ht) h.thin
  have hf := forcing_pos (h.station _ hx).box.pos S.D.p
  refine ⟨LowerSlope.positive hm he h.start.m hx,LowerSlope.positive hj he h.start.j hx,?_,?_⟩
  · exact h.metric.robust h.driven (guard_pow he h.start.m hm) h.thin.initial hf.le
      h.start.col (fun _ ht => (hg _ ht).proj (h.station _ ht) h.thin) hx
  exact h.metric.robust h.driven₁ (guard_cross he h.start.m h.start.j hm hj) h.thin.initial hf.le
    h.start.vari (fun _ ht => (hg _ ht).proj₁ (h.station _ ht) h.thin) hx

theorem gap_pos (hx : x ∈ Icc a b) : 0 < S.gap e d x := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hp := (h.start.mono (h.thin.thicker h.metric.1.large)).gap_pos (h.station _ ha) h.thin
  refine strict_of_improve h.cont hp ?_ x hx
  intro t ht hw
  exact ((h.sub ht.2).improve (fun _ hy => gap_nonneg.mp (hw _ hy))
    (right_mem_Icc.mpr ht.1)).gap_pos (h.station _ ht) h.thin

theorem loose (hx : x ∈ Icc a b) : S.Loose e d x :=
  gap_nonneg.mp (h.gap_pos hx).le

theorem sharp (hx : x ∈ Icc a b) :
    S.Sharp e d x (thickness K L H S.D.p) :=
  h.improve (fun _ ht => h.loose ht) hx

theorem ample (hx : x ∈ Icc a b) : ‖S.y e d x‖ ≤ 2*S.m e d x :=
  (h.loose hx).size (h.station _ hx).box.line

theorem weight (hx : x ∈ Icc a b) :
    0 < S.m e d x ∧ S.m e d x ≤ K*S.δ :=
  ⟨(h.sharp hx).m,(h.station _ hx).ceiling⟩

end Segment


theorem StopAt.segment (h : S.StopAt e d t) (hs : S.Stage) (F : S.Model e)
    (hb : ∀ x ∈ Icc S.left S.right, S.D.Box e x r K L)
    (hm : Ready S.D.fixed S.D.P.u S.D.P.v e L)
    (hn : Narrow S.D.p S.δ r K L H) (hi : S.Sharp e d S.left H) :
    S.Segment S.left (S.D.X t) e d r K L H := by
  have ht := hs.span (h.mem hs)
  refine ⟨hn,hm.sub ((Icc_subset_Icc hs.ordered ht.2).trans hs.subset),hi,?_⟩
  intro x hx
  have hx' : x ∈ Icc S.start (S.D.X t) := ⟨hs.ordered.trans hx.1,hx.2⟩
  have hv := (F.of_stop hs h).mono (Icc_subset_uIcc hx')
  have h₀ := hb x ⟨hx.1,hx.2.trans ht.2⟩
  have h₁ := h.bound hx'
  exact ⟨h₀,hv.axes h₀.line (h₀.data.diff (h₁.trans hn.size)),h₁⟩

end Shot
end ReturnLaws
