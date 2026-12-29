module

public import Statement
public import Proofs.ShotArrival

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Damping the upstream discrepancy before entering the local cone -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def envelope (S : Shot s) (e d L a x : ℝ) :=
  S.M e d x^(S.D.p+1) + tail L e a x

structure Preparation (S : Shot s) (e d a r K L R Q A ξ : ℝ) : Prop where
  route : S.Approach e d S.left R Q A ξ
  span : a ∈ Icc S.start S.left
  boxes : ∀ x ∈ Icc a S.left, S.D.Box e x r K L
  metric : Ready S.D.fixed a S.left e L
  ball : S.δ ≤ r
  init : (1+K)*2*Real.exp (-(3*ξ)/e) ≤ 1
  fade : tail L e a S.left ≤ S.M e d S.left^(S.D.p+1)

namespace Preparation
variable (h : S.Preparation e d a r K L R Q A ξ)
include h

theorem sub (hx : x ∈ Icc a S.left) : x ∈ Icc S.start S.left := Icc_subset_Icc_left h.span.1 hx

theorem pos (hx : x ∈ Icc a S.left) : 0 < S.M e d x :=
  (h.route.early _ (h.sub hx)).pos h.metric.2.1

theorem station (hx : x ∈ Icc a S.left) : S.Station e d x r K L := by
  have hb := h.route.radius_bound (h.sub hx)
  have ht := h.boxes _ hx
  have hf := h.route.valid h.route.journey.model.some (h.sub hx)
  exact ⟨ht,hf.axes ht.line (ht.data.diff (hb.trans h.ball)),hb⟩

theorem guard : Guard (S.envelope e d L a) a S.left e L := by
  have he := h.metric.2.1
  refine (guard_pow he (h.pos (left_mem_Icc.mpr h.span.2)) ?_).add (tail_guard L he _ _)
  intro t ht
  have h₀ := (h.pos ht).le
  have hb := h.boxes _ ht
  refine ⟨h₀,_,M_deriv hb.line d,?_⟩
  rw [← mul_assoc,mul_one_div_cancel he.ne',one_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp hb.rate).1,budget_pos h.metric.1.pos S.D.p]) h₀

theorem init_le : ‖S.z e d a‖ ≤ 1*S.envelope e d L a a ∧
    ‖S.z₁ e d a‖ ≤ 1*S.envelope e d L a a := by
  have hx := left_mem_Icc.mpr h.span.2
  have hb := h.boxes a hx
  have hk := hb.pos
  have hm := h.pos hx
  have h₁ : (1+K)*(2*S.M e d a) ≤ 1*S.envelope e d L a a := by
    rw [← mul_assoc,one_mul,envelope,tail,sub_self,mul_zero,zero_div,Real.exp_zero]
    exact ((mul_le_mul_of_nonneg_left ((h.route.early _ h.span).small h.metric.2.1)
      (by positivity)).trans h.init).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨hy,hv⟩ := h.route.size h.span
  exact ⟨(hb.proj _).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans h₁),
    (hb.proj _).trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans h₁)⟩


theorem force (hx : x ∈ Icc a S.left) :
    ‖S.D.P.proj e x (S.source e d x)‖ ≤ forcing K S.D.p * S.envelope e d L a x ∧
    ‖S.D.P.proj e x (S.tangentSource e d x)‖ ≤ forcing K S.D.p * S.envelope e d L a x := by
  have hs := h.station hx
  have hb := hs.bound.trans h.ball
  obtain ⟨hy,hv⟩ := h.route.size (h.sub hx)
  have hk := forcing_pos hs.box.pos S.D.p
  have hh : forcing K S.D.p * S.M e d x^(S.D.p+1) ≤ forcing K S.D.p * S.envelope e d L a x :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tail_pos _ _ _ _).le) hk.le
  refine ⟨(hs.box.proj _).trans ((hs.box.force hy hb).trans hh),?_⟩
  rw [pow_succ] at hh
  exact (hs.box.proj _).trans ((hs.box.force₁ (h.pos hx).le hy hb hv).trans hh)

theorem driver : Driven S.D.fixed (S.D.P.damper e) (S.z e d)
    (fun x => S.D.P.proj e x (S.source e d x)) a S.left e L :=
  ⟨fun _ hx => (h.station hx).axes.z_deriv.hasDerivWithinAt,fun _ hx => (h.boxes _ hx).near⟩

theorem driver₁ : Driven S.D.fixed (S.D.P.damper e) (S.z₁ e d)
    (fun x => S.D.P.proj e x (S.tangentSource e d x)) a S.left e L :=
  ⟨fun _ hx => (h.station hx).axes.z₁_deriv.hasDerivWithinAt,fun _ hx => (h.boxes _ hx).near⟩

theorem launch (hu : S.fromU = true) (hξ : 0 < ξ)
    (hm : Real.exp (-(ξ/2)/e) ≤ S.scaledM e d S.left)
    (hk : K * Real.exp (-(ξ/2)/e) ≤ 1/2) :
    S.Launch e d K (ξ/2) (allowanceCost K L S.D.p) := by
  have hx := right_mem_Icc.mpr h.span.2
  have hb := h.boxes _ hx
  have ht := h.route.arrival hu hb hξ hm
  have hf := forcing_pos hb.pos S.D.p
  have hh : thickness K L 1 S.D.p * S.envelope e d L a S.left ≤
      2*thickness K L 1 S.D.p * S.M e d S.left^(S.D.p+1) := by
    have hc := thickness_pos hb.pos h.metric.1.pos zero_le_one S.D.p
    rw [envelope]
    linarith only [mul_le_mul_of_nonneg_left h.fade hc.le]
  refine ⟨ht,sharp_of_relative hb.pos h.metric.1.pos (h.pos hx) (ht.2.1.trans hk) ?_ ?_⟩
  · exact (h.metric.robust h.driver h.guard zero_le_one hf.le h.init_le.1
      (fun _ hy => (h.force hy).1) hx).trans hh
  exact (h.metric.robust h.driver₁ h.guard zero_le_one hf.le h.init_le.2
    (fun _ hy => (h.force hy).2) hx).trans hh

end Preparation
end Shot
end ReturnLaws
