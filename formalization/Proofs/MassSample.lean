module

public import Statement
public import Proofs.MassDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform constants for a stopped shot in the mass law -/

theorem Comparable.enlarge {C B x y : ℝ} (h : Comparable C x y) (hC : 0 < C) (hle : C ≤ B) :
    Comparable B x y := by
  have hx : 0 < x := pos_of_mul_pos_right (h.1.trans_le h.2.1) hC.le
  exact ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right hle hx.le),
    h.2.2.trans (mul_le_mul_of_nonneg_right hle h.1.le)⟩

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem HitSigns.mono (h : S.HitSigns T e d C) (hc : 0 < C) (hle : C ≤ B) :
    S.HitSigns T e d B := by
  refine ⟨h.1,h.2.1,?_⟩
  intro hp u hu hh
  obtain ⟨ht,hv⟩ := h.2.2 hp u hu hh
  exact ⟨ht.enlarge hc hle,hv.enlarge hc hle⟩

structure Density (S : Shot s) (e d x C : ℝ) : Prop where
  axes : S.Axes e d x
  amplitude : S.m e d x ∈ Ioc 0 1
  size : 0 < S.M e d x
  column : ‖S.y e d x‖ ≤ 2*S.m e d x
  gradient : S.Gradient e d x C

structure Sample (S : Shot s) (T e d C ξ : ℝ) : Prop where
  stage : S.Stage
  feedback : 0 < S.D.c
  length : 0 < T
  window : T < S.T₁/2
  eps : 0 < e
  height : 0 < d
  large : 1 ≤ C
  exponent : 0 < ξ
  model : Nonempty (S.Model e)
  ray : S.Ray e C
  cone : S.Cone e d C ξ
  signs : S.HitSigns T e d C
  direct : S.fromU = false → S.W e d S.left = 1
  init : |S.W e d S.left - 1| ≤ C * Real.exp (-ξ/e)
  density : ∀ t, S.StopAt e d t → ∀ x ∈ Icc S.left (S.D.X t), S.Density e d x C

theorem Sample.identity (h : S.Sample T e d C ξ) : S.Identity e d C ξ := by
  refine ⟨h.direct,h.init,?_⟩
  intro t ht x hx
  have hv := (h.density t ht x hx).gradient
  exact ⟨hv.pos,hv.lower,hv.close,hv.slope.deriv,hv.decreasing⟩

structure MassSetup (S : Shot s) (r K L H B : ℝ) : Prop where
  experiment : S.Experiment r K L H
  positive : 0 < S.D.c
  cost : 0 < B
  estimate : Small fun e => ∀ x ∈ Icc S.left S.right,
    |S.D.projected e x - S.D.c| ≤ B * (|x-S.D.P.b|+e)
  bound : K*colCost K (thickness K L H S.D.p) S.D.p * (K*S.δ) ≤ S.D.c/4

theorem setups (h : D.Admissible fromU) (hc : 0 < D.c) :
    Outer D fromU (fun S => ∃ r K L H B, S.MassSetup r K L H B) := by
  obtain ⟨ρ,r,K,L,C,hr⟩ := h.region
  obtain ⟨B,hB,hb⟩ := h.coefficient
  let H := allowanceCost K L D.p
  have hl := transfer_local h
    (P := fun e x => |D.projected e x - D.c| ≤ B * (|x-D.P.b|+e)) hb
  filter_upwards [bases hr,hl] with T hT ht
  refine ⟨hT.1,hT.2.1,?_⟩
  filter_upwards [hT.2.2,small_radii h K L H,ScaleLimit.mul_small
    (K*colCost K (thickness K L H D.p) D.p*K) (by positivity : 0 < D.c/4)] with δ hδ hs hm
  obtain ⟨R,Q,hq⟩ := hδ
  refine ⟨r,K,L,H,B,⟨hq.equipped,⟨R,Q,hq.route⟩,hs⟩,hc,hB,ht,?_⟩
  rw [← mul_assoc]
  exact hm.le


namespace MassSetup
variable (h : S.MassSetup r K L H B)
include h

theorem stage : S.Stage := h.experiment.equipped.stage

theorem density (hc : S.Core e r K L H) (hi : S.Launch e d C ξ H) (hr : S.Ray e C) (hd : 0 < d)
    (he : ∀ x ∈ Icc S.left S.right, |S.D.projected e x - S.D.c| ≤ B * (|x-S.D.P.b|+e))
    (hb : B ≤ C) (hk : K*colCost K (thickness K L H S.D.p) S.D.p ≤ C)
    (ht : S.StopAt e d t) (hx : x ∈ Icc S.left (S.D.X t)) : S.Density e d x C := by
  have hs := hc.segment ht hi.sharp
  have hh := hs.shape hx
  have ha := (hs.station _ hx).axes
  have h₀ := (h.stage.span (ht.mem h.stage)).2
  have hx' := Icc_subset_Icc_right h₀ hx
  obtain ⟨u,hu,hu'⟩ := h.stage.cover hx'
  have hp : |S.D.projected e x - S.D.c| ≤ |S.D.c|/4 := by
    rw [← hu']
    exact (hr.2.2.2.2 _ hu).2.2.2.2.2.2.1
  have hm := M_pos hh.box.line hr.dlin hd
  have hl := hh.box.pos
  have hu := colCost_pos hl hh.pos S.D.p
  have hv := ha.line.pos
  exact ⟨ha,⟨hh.m,hh.small⟩,hm,hh.size,hh.gradient ha h.positive hm
    ((mul_le_mul_of_nonneg_left (hs.weight hx).2 (mul_pos hl hu).le).trans h.bound)
    hp ((he _ hx').trans (mul_le_mul_of_nonneg_right hb (by positivity))) hk⟩

theorem samples : S.Inner fun T => ∀ ω₀, Allowance ω₀ → ∃ C > 0, ∃ ξ > 0,
    Small fun e => S.Ray e C ∧ ∀ d, Wide ω₀ e d → S.Sample T e d C ξ := by
  filter_upwards [h.experiment.signs,ScaleLimit.pos] with T hT ht
  refine ⟨hT.1,?_⟩
  intro ω₀ hω
  have hg := h.experiment.equipped
  obtain ⟨A,ha,hs⟩ := hT.2 ω₀ hω
  obtain ⟨M,_,ξ,hξ,hl⟩ := hg.launch ω₀ hω
  obtain ⟨R,_,hr⟩ := hg.ray
  obtain ⟨Q,_,hq⟩ := h.stage.start_error hξ M
  let J := thickness K L H S.D.p
  let U := K*colCost K J S.D.p
  let V := K*tangentCost K J S.D.p
  let C := max (max (max 1 B) (max A M)) (max (max R Q) (max J (max U V)))
  have hcc : 1 ≤ C ∧ B ≤ C ∧ A ≤ C ∧ M ≤ C ∧ R ≤ C ∧ Q ≤ C ∧ J ≤ C ∧ U ≤ C ∧ V ≤ C := by
    simp [C,le_max_iff]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hcc
  refine ⟨C,one_pos.trans_le h₁,ξ,hξ,?_⟩
  filter_upwards [hs,hl,hr,hq,hg.core,h.estimate] with e hsi hli hri hqi hc he
  have hry := hri.mono h₅
  refine ⟨hry,?_⟩
  intro d hd
  have hi := (hli d hd).mono h₄
  obtain ⟨hdir,hinit⟩ := hqi d hd.1 (hli d hd).entrance
  exact ⟨h.stage,h.positive,ht,hT.1,hc.metric.2.1,hd.1,h₁,hξ,hc.model,hry,
    hc.cone hi h₇ h₈ h₉,(hsi d hd).mono ha h₃,hdir,
    hinit.trans (mul_le_mul_of_nonneg_right h₆ (Real.exp_pos _).le),
    fun _ ht _ hx => h.density hc hi hry hd.1 he h₂ h₈ ht hx⟩

end MassSetup
end Shot
end ReturnLaws
