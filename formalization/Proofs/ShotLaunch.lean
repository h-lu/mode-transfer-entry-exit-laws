module

public import Statement
public import Proofs.ShotDamping

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Choice of the entrance section and the uniform launch estimates -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def Past (D : Feedback s) (L a x : ℝ) :=
  -decay L * (x-a) < ((D.p:ℝ)+1)*D.P.S x

structure Base (S : Shot s) (ρ r K L C R Q : ℝ) : Prop where
  region : S.D.Region S.fromU ρ r K L C
  route : S.Route R Q
  inside : Icc S.left S.right ⊆ Ioo (S.D.P.b-ρ) (S.D.P.b+ρ)
  past : Past S.D L (S.D.P.b-ρ) S.left
  thin : Narrow S.D.p S.δ r K L (allowanceCost K L S.D.p)

theorem placements (h : D.Region fromU ρ r K L C) :
    Small fun T => ∀ x ∈ Icc (D.X (-T)) (D.X T), Past D L (D.P.b-ρ) x := by
  apply h.admissible.near
  have hs := h.admissible.regular
  have ha : ContinuousAt (fun x => -decay L * (x-(D.P.b-ρ))) D.P.b := by fun_prop
  have hb := (hs.data hs.center).2.2.continuousAt.const_mul ((D.p:ℝ)+1)
  apply ha.eventually_lt hb
  rw [hs.value,mul_zero,sub_sub_cancel]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (decay_pos h.ctrl.pos)) h.width

theorem bases (h : D.Region fromU ρ r K L C) :
    Outer D fromU (fun S => ∃ R Q, S.Base ρ r K L C R Q) := by
  have ha := allowanceCost_pos (zero_lt_one.trans_le h.large) h.ctrl.pos D.p
  filter_upwards [routes h.admissible,h.inside,placements h,ScaleLimit.pos] with T ht hi hp hT
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2,narrow h.admissible.order h.radius h.large h.ctrl.pos ha.le]
    with δ hd hn
  obtain ⟨R,Q,hq⟩ := hd
  refine ⟨R,Q,h,hq,hi,hp _ ?_,hn⟩
  exact left_mem_Icc.mpr (ht.1.2.2.2.1.monotoneOn
    (left_mem_Icc.mpr (neg_lt_self hT).le) (right_mem_Icc.mpr (neg_lt_self hT).le)
      (neg_lt_self hT).le)

theorem Stage.tail (hs : S.Stage) (hp : Past S.D L a S.left) (hω : Allowance ω₀) :
    Small fun e => ∀ d, Wide ω₀ e d →
      Lyapunov.tail L e a S.left ≤ S.M e d S.left^(S.D.p+1) := by
  have hl : Tendsto (fun η => ((S.D.p:ℝ)+1)*(S.D.P.S S.left - η))
      (𝓝[>] 0) (𝓝 (((S.D.p:ℝ)+1)*S.D.P.S S.left)) := by
    simpa using (ScaleLimit.id_zero.const_sub (S.D.P.S S.left)).const_mul ((S.D.p:ℝ)+1)
  obtain ⟨η,hη,hη'⟩ := (ScaleLimit.pos.and (hl.eventually (lt_mem_nhds hp))).exists
  have hh := hs.subset (show S.left ∈ Icc S.start S.right from ⟨hs.ordered,hs.left_le⟩)
  filter_upwards [hs.range hω hη,ScaleLimit.pos] with e hm he
  intro d hd
  rw [M_scale]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (hm d hd _ hh).1 (Real.exp_pos _).le) _)
  rw [Lyapunov.tail,← Real.exp_add,← Real.exp_nat_mul,Nat.cast_succ,← add_div,
    ← mul_div_assoc,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by simpa only [sub_eq_add_neg] using hη'.le) he.le


namespace Base
variable (h : S.Base ρ r K L C R Q)
include h

theorem stage : S.Stage := h.route.stage

theorem core : Small fun e => S.Core e r K L (allowanceCost K L S.D.p) := by
  obtain ⟨_,_,hj⟩ := h.route.journeys
  filter_upwards [hj,h.region.box,h.region.ctrl.ready] with e he hb hm
  exact ⟨h.stage,he.model,fun _ hx => hb _ (Ioo_subset_Icc_self (h.inside hx)),hm,h.thin⟩

theorem ray : Small fun e => S.Ray e C :=
  h.stage.ray (h.region.strip.mono fun _ hb _ hx => hb _ (Ioo_subset_Icc_self (h.inside hx)))

theorem start (hu : S.fromU = true) : S.D.P.b-ρ ∈ Icc S.start S.left := by
  simp only [Shot.start,hu,↓reduceIte]
  exact ⟨h.region.lower.le,(h.inside (left_mem_Icc.mpr h.stage.left_le)).1.le⟩

theorem launch (ω₀ : ℝ → ℝ) (hω : Allowance ω₀) :
    ∃ B > 0, ∃ ξ > 0, Small fun e => ∀ d, Wide ω₀ e d →
      S.Launch e d B ξ (allowanceCost K L S.D.p) := by
  have ht : S.left ∈ Icc S.start S.right := ⟨h.stage.ordered,h.stage.left_le⟩
  obtain ⟨A,_,ξ,hξ,ha⟩ := h.route.approach ht h.stage.left_mem.2 hω
  have hk := zero_lt_one.trans_le h.region.large
  refine ⟨K,hk,ξ/2,half_pos hξ,?_⟩
  filter_upwards [ha,h.region.box,h.region.ctrl.ready,h.stage.tail h.past hω,
    h.stage.range hω (half_pos hξ),ScaleLimit.linear (by positivity : 0 < 3*ξ) ((1+K)*2),
    ScaleLimit.linear (half_pos hξ) K,ScaleLimit.id_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with e ho hb hm hf hr hi hi' he
  intro d hd
  have ha' := ho d hd
  have hx := right_mem_Icc.mpr h.stage.ordered
  have hp := (ha'.early _ hx).pos hm.2.1
  rcases (show S.fromU = false ∨ S.fromU = true by cases S.fromU <;> simp) with hu|hu
  · have hh := (ha'.early _ hx).small hm.2.1
    exact Launch.direct ha'.journey.model.some h.stage hu ha'.journey.line hp
      (by linarith only [hh,hp,ha'.radius]) hk.le h.thin.initial _
  have hs := h.inside (left_mem_Icc.mpr h.stage.left_le)
  have hg : Icc (S.D.P.b-ρ) S.left ⊆ Icc (S.D.P.b-ρ) (S.D.P.b+ρ) := Icc_subset_Icc_right hs.2.le
  have h₀ : S.Preparation e d (S.D.P.b-ρ) r K L R Q A ξ :=
    ⟨ha',h.start hu,fun _ hx' => hb _ (hg hx'),
      hm.sub (hg.trans (h.region.interior.trans Ioo_subset_Icc_self)),h.thin.size,
      hi.trans (by linarith),hf _ hd⟩
  exact h₀.launch hu hξ (hr d hd _ (h.stage.subset ht)).1 (hi'.trans he.le)

theorem equipped : S.Equipped r K L (allowanceCost K L S.D.p) :=
  ⟨h.stage,h.thin,⟨C,h.region.pos,h.ray⟩,h.core,h.launch⟩

end Base
end Shot
end ReturnLaws
