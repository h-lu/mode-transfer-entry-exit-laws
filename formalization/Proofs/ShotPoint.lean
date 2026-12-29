module

public import Statement
public import Proofs.ShotTerm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The two scalar equations at physical points of the stopped experiment -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback

namespace Shape
variable (h : S.Shape e d x r K L C)
include h

theorem col_error :
    |S.D.P.dual e x (S.source e d x) - S.D.projected e x * S.m e d x^(S.D.p+1)| ≤
      K*colCost K C S.D.p * S.m e d x^(S.D.p+2) := by
  have hh := (h.box.test _).trans (mul_le_mul_of_nonneg_left h.main h.box.pos.le)
  rw [map_sub,map_smul,smul_eq_mul,mul_comm (S.m e d x^_),← mul_assoc] at hh
  exact hh

theorem m_log (ha : S.Axes e d x) :
    |e * deriv (fun y => Real.log (S.m e d y)) x - S.D.P.linearRate e x -
      S.D.projected e x * S.m e d x^S.D.p| ≤
      K*colCost K C S.D.p * S.m e d x^(S.D.p+1) := by
  rw [ha.m_log h.m,div_sub' h.m.ne',abs_div,abs_of_pos h.m,div_le_iff₀ h.m,
    mul_comm (S.m e d x),mul_assoc (S.D.projected e x),← pow_succ, mul_assoc (K*_),← pow_succ]
  exact h.col_error

theorem j_log (ha : S.Axes e d x) :
    |e * deriv (fun y => Real.log (S.j e d y)) x - S.D.P.linearRate e x -
      ((S.D.p:ℝ)+1) * S.D.projected e x * S.m e d x^S.D.p| ≤
      K*tangentCost K C S.D.p * S.m e d x^(S.D.p+1) := by
  have hh := (h.box.test _).trans (mul_le_mul_of_nonneg_left h.tangent h.box.pos.le)
  rw [map_sub,map_smul,smul_eq_mul] at hh
  rw [ha.j_log h.j,div_sub' h.j.ne',abs_div,abs_of_pos h.j,div_le_iff₀ h.j]
  unfold projected
  unfold leading at hh
  convert hh using 1
  · congr 1
    ring
  ring

theorem point (ha : S.Axes e d x) (h₀ : C ≤ B)
    (h₁ : K*colCost K C S.D.p ≤ B) (h₂ : K*tangentCost K C S.D.p ≤ B) :
    S.Point e d x B := by
  have hs := h.sharp.mono h₀
  have hp := pow_nonneg h.m.le (S.D.p+1)
  refine ⟨h.m,h.j,hs.col,?_,ha.m_eq,ha.z_eq,?_,?_⟩
  · simpa only [mul_assoc] using hs.vari
  · exact (h.m_log ha).trans (mul_le_mul_of_nonneg_right h₁ hp)
  exact (h.j_log ha).trans (mul_le_mul_of_nonneg_right h₂ hp)

end Shape


theorem Entrance.mono (h : S.Entrance e d C ξ) (hle : C ≤ B) : S.Entrance e d B ξ := by
  have ht := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-ξ/e)).le
  exact ⟨h.1,h.2.1.trans ht,h.2.2.1,fun hu x hx => (h.2.2.2 hu x hx).trans ht⟩

structure Core (S : Shot s) (e r K L H : ℝ) : Prop where
  stage : S.Stage
  model : Nonempty (S.Model e)
  box : ∀ x ∈ Icc S.left S.right, S.D.Box e x r K L
  metric : Ready S.D.fixed S.D.P.u S.D.P.v e L
  narrow : Narrow S.D.p S.δ r K L H

structure Launch (S : Shot s) (e d C ξ H : ℝ) : Prop where
  entrance : S.Entrance e d C ξ
  sharp : S.Sharp e d S.left H

theorem Launch.mono (h : S.Launch e d C ξ H) (hle : C ≤ B) : S.Launch e d B ξ H :=
  ⟨h.entrance.mono hle,h.sharp⟩

theorem Launch.direct (F : S.Model e) (hs : S.Stage) (hu : S.fromU = false)
    (hl : S.D.P.Line e S.left) (hp : 0 < S.M e d S.left)
    (hm : S.M e d S.left < S.δ) (hC : 0 ≤ C) (hH : 0 ≤ H) (ξ : ℝ) :
    S.Launch e d C ξ H := by
  obtain ⟨he,hz,hz'⟩ := F.direct hs hu hl hp hm hC ξ
  obtain ⟨h₁,h₂,_⟩ := he.2.2.1 hu
  refine ⟨he,h₁.symm ▸ hp,h₂.symm ▸ hp,?_,?_⟩
  · rw [hz,norm_zero,h₁]; positivity
  rw [hz',norm_zero,h₁,h₂]; positivity

namespace Core
variable (h : S.Core e r K L H)
include h

theorem segment (ht : S.StopAt e d t) (hi : S.Sharp e d S.left H) :
    S.Segment S.left (S.D.X t) e d r K L H :=
  ht.segment h.stage h.model.some h.box h.metric h.narrow hi

theorem cone (hi : S.Launch e d B ξ H)
    (h₀ : thickness K L H S.D.p ≤ B)
    (h₁ : K*colCost K (thickness K L H S.D.p) S.D.p ≤ B)
    (h₂ : K*tangentCost K (thickness K L H S.D.p) S.D.p ≤ B) :
    S.Cone e d B ξ := by
  refine ⟨hi.entrance,h.model.some.stop h.stage hi.entrance.1,?_⟩
  intro t ht x hx
  have hg := h.segment ht hi.sharp
  exact (hg.shape hx).point (hg.station _ hx).axes h₀ h₁ h₂

end Core


/-- The same constants apply to the direct input and to the transported input. -/
structure Equipped (S : Shot s) (r K L H : ℝ) : Prop where
  stage : S.Stage
  narrow : Narrow S.D.p S.δ r K L H
  ray : ∃ C > 0, Small fun e => S.Ray e C
  core : Small fun e => S.Core e r K L H
  launch : ∀ ω₀, Allowance ω₀ → ∃ C > 0, ∃ ξ > 0, Small fun e =>
    ∀ d, Wide ω₀ e d → S.Launch e d C ξ H

theorem Equipped.cones (h : S.Equipped r K L H) (ω₀ : ℝ → ℝ) (hω : Allowance ω₀) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => S.Ray e C ∧ ∀ d, Wide ω₀ e d → S.Cone e d C ξ := by
  obtain ⟨A,hA,ha⟩ := h.ray
  obtain ⟨B,_,ξ,hξ,hb⟩ := h.launch ω₀ hω
  let M := thickness K L H S.D.p
  let C := max A (max B (max M (max (K*colCost K M S.D.p) (K*tangentCost K M S.D.p))))
  have hh : A ≤ C ∧ B ≤ C ∧ M ≤ C ∧ K*colCost K M S.D.p ≤ C ∧ K*tangentCost K M S.D.p ≤ C := by
    unfold C
    grind
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  refine ⟨C,hA.trans_le h₁,ξ,hξ,?_⟩
  filter_upwards [ha,hb,h.core] with e hr hl hc
  exact ⟨hr.mono h₁,fun d hd => hc.cone ((hl d hd).mono h₂) h₃ h₄ h₅⟩

end Shot
end ReturnLaws
