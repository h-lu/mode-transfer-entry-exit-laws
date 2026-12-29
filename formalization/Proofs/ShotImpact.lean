module

public import Statement
public import Proofs.ShotRadial

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Sign test and both comparisons for the stopped shot -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def transverse (S : Shot s) (e d x : ℝ) :=
  ‖e • deriv (S.y e d) x - (S.D.c * S.m e d x^(S.D.p+1)) • S.D.P.unit e x‖ ≤
    |S.D.c| * S.m e d x^(S.D.p+1) / 4

structure Impact (S : Shot s) (e d t : ℝ) : Prop where
  stage : S.Stage
  hit : S.Hit e d t
  axes : S.Axes e d (S.D.X t)
  size : S.m e d (S.D.X t) ∈ Icc (S.δ/2) 1
  pos : 0 < S.j e d (S.D.X t)
  col : ‖S.z e d (S.D.X t)‖ ≤ S.m e d (S.D.X t) / 4
  vari : ‖S.z₁ e d (S.D.X t)‖ ≤ S.j e d (S.D.X t) / 4
  speed : deriv S.D.X t ∈ Icc (1/2) 2
  normal : S.transverse e d (S.D.X t)

def lower (S : Shot s) := S.D.c*(S.δ/2)^(S.D.p+1)/8

def impactCost (S : Shot s) := max 4 (max (1 / S.lower) (4*S.D.c))

theorem cost_ge (S : Shot s) : 4 ≤ S.impactCost := le_max_left _ _
theorem cost_pos (S : Shot s) : 0 < S.impactCost := lt_of_lt_of_le (by norm_num) S.cost_ge

namespace Impact
variable (h : S.Impact e d t)
include h

theorem m : 0 < S.m e d (S.D.X t) := (half_pos h.stage.pos).trans_le h.size.1

theorem angle : radial (S.y e d (S.D.X t)) (S.D.P.unit e (S.D.X t)) ∈ Icc (1/2) 1 :=
  directional (h.hit.norm_pos h.stage) h.m h.axes.line.norm h.col

theorem sign : 0 < S.D.c := by
  rcases h.stage.admissible.leading.lt_or_gt with hc|hc
  · have hv := h.normal
    unfold transverse at hv
    rw [abs_of_neg hc,neg_mul] at hv
    have h₀ := mul_neg_of_neg_of_pos hc (pow_pos h.m (S.D.p+1))
    exact False.elim ((radial_negative (h.hit.norm_pos h.stage) h.angle h₀ hv).not_ge
      (h.hit.radial_nonneg h.stage h.axes))
  exact hc

theorem input :
    Comparable S.impactCost
      (deriv (fun w => ‖S.y e (d*Real.exp w) (S.D.X t)‖) 0) (S.j e d (S.D.X t)) := by
  rw [h.hit.input_eq h.stage]
  obtain ⟨hl,hu⟩ := radial_lower (h.hit.norm_pos h.stage) h.angle h.pos h.vari
  have hv := (show 0 < S.j e d (S.D.X t)/4 by have := h.pos; positivity).trans_le hl
  exact ⟨h.pos,by linarith only [hl,mul_le_mul_of_nonneg_right S.cost_ge hv.le],
    hu.trans (mul_le_mul_of_nonneg_right (by linarith only [S.cost_ge]) h.pos.le)⟩


theorem speed_bounds :
    e * deriv (fun u => ‖S.y e d (S.D.X u)‖) t ∈ Icc S.lower (4*S.D.c) := by
  rw [h.hit.time_eq h.stage h.axes]
  have hc := h.sign
  have hv := h.normal
  unfold transverse at hv
  rw [abs_of_pos hc] at hv
  have hp := mul_pos hc (pow_pos h.m (S.D.p+1))
  obtain ⟨hl,hh⟩ := radial_lower (h.hit.norm_pos h.stage) h.angle hp hv
  have hδ := half_pos h.stage.pos
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h.size.1 (S.D.p+1)) hc.le
  have hm' := mul_le_mul_of_nonneg_left
    (pow_le_one₀ h.m.le h.size.2 (n := S.D.p+1)) hc.le
  constructor
  · apply le_trans _ (mul_le_mul hl h.speed.1 (by norm_num) (le_trans (by positivity) hl))
    unfold lower
    linarith only [hm]
  apply (mul_le_mul hh h.speed.2 ((show (0:ℝ) ≤ 1/2 by norm_num).trans h.speed.1)
    (by positivity)).trans
  linarith only [hm']

theorem time :
    Comparable S.impactCost (deriv (fun u => ‖S.y e d (S.D.X u)‖) t) (1/e) := by
  have he := h.axes.line.pos
  have hl : 0 < S.lower := by
    have := h.sign
    have := h.stage.pos
    unfold lower
    positivity
  have h₁ : 1 / S.lower ≤ S.impactCost := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : 4*S.D.c ≤ S.impactCost := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht := h.speed_bounds
  refine ⟨one_div_pos.mpr he,?_,?_⟩
  · rw [div_le_iff₀ he,mul_assoc,mul_comm _ e]
    exact ((div_le_iff₀ hl).mp h₁).trans
      (mul_le_mul_of_nonneg_left ht.1 S.cost_pos.le)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ he,mul_comm]
  exact ht.2.trans h₂

end Impact

theorem Shape.impact (h : S.Shape e d (S.D.X t) r K L C) (hs : S.Stage) (ht : S.Hit e d t)
    (ha : S.Axes e d (S.D.X t)) (hv : deriv S.D.X t ∈ Icc (1/2) 2)
    (hm : C*S.m e d (S.D.X t)^S.D.p ≤ 1/4)
    (hn : S.transverse e d (S.D.X t)) : S.Impact e d t := by
  have hl := h.size
  rw [ht.size] at hl
  refine ⟨hs,ht,ha,⟨by linarith only [hl],h.small⟩,h.j,?_,?_,hv,hn⟩
  · apply h.sharp.col.trans
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hm h.m.le).trans_eq (by ring)
  apply h.sharp.vari.trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm h.j.le).trans_eq (by ring)

end Shot
end ReturnLaws
