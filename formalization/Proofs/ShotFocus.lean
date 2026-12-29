module

public import Statement
public import Proofs.ShotImpact

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform observation conditions, with the radius chosen before the inner window -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

structure HitSmall (D : Feedback s) (δ K L H η : ℝ) : Prop where
  pos : 0 < η
  amplitude : K*δ ≤ η
  angle : thickness K L H D.p * η ≤ 1/4
  sign : radialBound D K L (thickness K L H D.p) * η ≤ |D.c|/4

theorem small_radii (h : D.Admissible fromU) (K L H : ℝ) :
    Small fun δ => ∃ η, HitSmall D δ K L H η := by
  have hc := abs_pos.mpr h.leading
  obtain ⟨η,hη,ht,hs⟩ := (ScaleLimit.pos.and ((ScaleLimit.mul_small (thickness K L H D.p)
    (by norm_num : (0:ℝ) < 1/4)).and (ScaleLimit.mul_small
      (radialBound D K L (thickness K L H D.p)) (show 0 < |D.c|/4 by positivity)))).exists
  filter_upwards [ScaleLimit.mul_small K hη] with δ hδ
  exact ⟨η,hη,hδ.le,ht.le,hs.le⟩

structure Observation (S : Shot s) (e t L η : ℝ) : Prop where
  speed : deriv S.D.X t ∈ Icc (1/2) 2
  rate : |S.D.P.linearRate e (S.D.X t)| ≤ η*(S.δ/2)^S.D.p
  turn : ‖S.D.turn e (S.D.X t)‖ ≤ η*(S.δ/2)^S.D.p
  interval : ∃ a ∈ Icc S.left (S.D.X t), tail L e a (S.D.X t) ≤ η ∧
    ∀ x ∈ Icc a (S.D.X t), S.D.Accurate e x η

theorem Segment.impact (h : S.Segment S.left (S.D.X t) e d r K L H)
    (hs : S.Stage) (ht : S.Hit e d t) (ho : S.Observation e t L η)
    (hn : HitSmall S.D S.δ K L H η) : S.Impact e d t := by
  obtain ⟨a,ha,hf,hb⟩ := ho.interval
  have hx := right_mem_Icc.mpr (ha.1.trans ha.2)
  have hv := h.velocity hn.pos hn.amplitude hb ha hf
  have hm := (h.weight hx).2.trans hn.amplitude
  have hh := h.shape hx
  have ha' := (h.station _ hx).axes
  have ht' := hb _ (right_mem_Icc.mpr ha.2)
  have hz := hh.size
  rw [ht.size] at hz
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hs.pos).le
    (show S.δ/2 ≤ S.m e d (S.D.X t) by linarith only [hz]) S.D.p) hn.pos.le
  refine hh.impact hs ht ha' ho.speed ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (hh.power.trans hm) hh.pos.le).trans hn.angle
  exact (hh.vector ha' ht' hm (ho.rate.trans hp) (ho.turn.trans hp) hv).trans
    ((mul_le_mul_of_nonneg_right hn.sign (pow_pos hh.m _).le).trans_eq (by ring))

theorem Stage.speed (hs : S.Stage) :
    Small fun T => ∀ t ∈ Icc (-T) T, deriv S.D.X t ∈ Icc (1/2) 2 := by
  have hc := cd_deriv (m := 0) (hs.coord.1.at_point
    (show (0:ℝ) ∈ Icc (-S.T₁) S.T₁ from ⟨neg_nonpos.mpr hs.length.le,hs.length.le⟩)) (by simp)
  apply short_center
  apply hc.continuousAt.eventually
  rw [hs.coord.2.2.1]
  exact eventually_mem_set.mpr (Icc_mem_nhds (by norm_num) (by norm_num))

theorem shrink (hT : T ≤ S.T₁) :
    Icc (-T) T ⊆ Icc (-S.T₁) S.T₁ :=
  Icc_subset_Icc (neg_le_neg hT) hT


theorem transfer_local (h : D.Admissible fromU) {P : ℝ → ℝ → Prop}
    (hp : ∀ᶠ z in tube D.P.b, P z.1 z.2) :
    Small fun T => Small fun e => ∀ x ∈ Icc (D.X (-T)) (D.X T), P e x := by
  obtain ⟨u,hu,hr⟩ := tube_interval hp
  exact (h.inside hu).mono fun _ ht => hr.mono fun _ he _ hx => he _ (Ioo_subset_Icc_self (ht hx))

theorem Stage.observations (hs : S.Stage) (hη : 0 < η) (hL : 0 < L) :
    Small fun T => Small fun e => ∀ t ∈ Icc (-T) T, S.Observation e t L η := by
  have hh := hs.admissible
  have h₀ := transfer_local hh (P := fun e x => S.D.Accurate e x η) (hh.accurate hη)
  obtain ⟨u,hu,h₁,h₂⟩ := (ScaleLimit.pos.and ((ScaleLimit.id_zero.eventually
    (gt_mem_nhds hs.length)).and h₀)).exists
  have hl : -u ∈ Icc (-S.T₁) S.T₁ :=
    shrink h₁.le (left_mem_Icc.mpr (neg_lt_self hu).le)
  have hr : u ∈ Icc (-S.T₁) S.T₁ :=
    shrink h₁.le (right_mem_Icc.mpr (neg_lt_self hu).le)
  have h₃ : -(u/2) ∈ Icc (-S.T₁) S.T₁ :=
    shrink h₁.le ⟨by linarith,by linarith⟩
  have hf := tail_small hL (hs.mono hl h₃ (by linarith)) hη
  have hδ := hs.pos
  have ht := transfer_local hh (P := fun e x => |S.D.P.linearRate e x| ≤ η*(S.δ/2)^S.D.p ∧
    ‖S.D.turn e x‖ ≤ η*(S.δ/2)^S.D.p) (hh.tight (by positivity))
  filter_upwards [hs.speed,ht,ScaleLimit.pos,
    ScaleLimit.id_zero.eventually (gt_mem_nhds (half_pos hu))] with T hv h₄ hT h₅
  have h₆ : T ≤ S.T₁ := by linarith
  filter_upwards [h₂,hf,h₄] with e hb ha hd
  intro t hy
  have hy' := shrink h₆ hy
  have hx : S.D.X t ∈ Icc (S.D.X (-T)) (S.D.X T) :=
    ⟨hs.mono.monotoneOn (shrink h₆ (left_mem_Icc.mpr (neg_lt_self hT).le)) hy' hy.1,
      hs.mono.monotoneOn hy' (shrink h₆ (right_mem_Icc.mpr (neg_lt_self hT).le)) hy.2⟩
  have hz := hs.mono.monotoneOn h₃ hy' ((neg_le_neg h₅.le).trans hy.1)
  refine ⟨hv _ hy,(hd _ hx).1,(hd _ hx).2,S.D.X (-u),
    ⟨(hs.span hl).1,(hs.mono hl h₃ (by linarith)).le.trans hz⟩,ha _ hz,?_⟩
  exact fun _ hx' => hb _ (Icc_subset_Icc_right (hs.mono.monotoneOn hy' hr
    (hy.2.trans (by linarith))) hx')

end Shot
end ReturnLaws
