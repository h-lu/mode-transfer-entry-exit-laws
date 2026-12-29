module

public import Statement
public import Proofs.SignedVector
public import Proofs.ExteriorTest
public import Proofs.ExteriorReading

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Signs of the extreme readings in compactified coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

open Window
variable {ws : List (Window k)} {W : Window k} {C : ℝ} {P : ℝ → Line k}
local notation "F" => G.current k m (chainOrder k m)

theorem both_signs (hw : Arrangement (G.circle m) ws) (hy : (y,x) ∈ angles ws a b)
    (he : compatible m G.c (0,y,x)) :
    (y ≤ 0 → Shows G.lo (G.angular k m (chainOrder k m) (0,y,x))) ∧
    (0 ≤ y → Shows G.hi (G.angular k m (chainOrder k m) (0,y,x))) := by
  have hx := (hc.short.2 x hy.1.2).1
  rcases hy.1.1.1.eq_or_lt with h|hl
  · rw [show y = _ from h.symm,angular_left]
    have hm : Mark G.lo (-G.D₀ x) := (near_mark hx.2.2 (by
      rw [neg_apply,neg_smul,hc.powers.extreme_axis hy.1.2 _ (Or.inl rfl)])).self_of_nhds
    exact ⟨fun _ => hm.shows,by intro h; linarith [Real.pi_pos]⟩
  rcases hy.1.1.2.eq_or_lt with h|hr
  · rw [show y = _ from h,angular_right]
    have hm : Mark G.hi (G.D₀ x) :=
      (near_mark hx.2.1 (hc.powers.extreme_axis hy.1.2 _ (Or.inr rfl))).self_of_nhds
    exact ⟨by intro h; linarith [Real.pi_pos],fun _ => hm.shows⟩
  have ht := Real.cos_pos_of_mem_Ioo (show y ∈ Ioo (-(π/2)) (π/2) from ⟨hl,hr⟩)
  simp only [compatible,zero_pow (by have := hc.powers.start; omega : m ≠ 0),zero_mul] at he
  have hx' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht.ne')
  have hf := hw.leader (angle_outside hy (Real.arctan_tan hl hr).symm)
  have hj : G.angular k m (chainOrder k m) (0,y,x) = Real.cos y • G.circle m (Real.tan y) := by
    rw [← hc.pencil,hc.powers.limit_eq,hx',angular,smul_add,smul_smul,Real.tan_eq_sin_div_cos,
      mul_div_cancel₀ _ ht.ne']
  rw [hj]
  exact ⟨fun _ => Pass.forward ⟨hf,fun _ _ hu => hc.head_ne hu⟩ ht,
    fun _ => Pass.forward ⟨hf,fun _ _ hu => hc.tail_ne hu⟩ ht⟩

theorem meet (hw : Arrangement (G.circle m) ws) (ht : Outside ws t) (hs : 0 ≤ t) :
    Small fun r => Pass (fun v => 0 < coordinate G.lo v * coordinate G.hi v) (F r t) := by
  have ha := hw.leader ht
  have hb : Pass (fun v => 0 < coordinate G.lo v * coordinate G.hi v) (G.circle m t) :=
    ⟨ha,fun _ _ hu => hc.aligned hs ha hu⟩
  have hf : Tendsto (fun r => F r t) (𝓝[>] 0) (𝓝 (G.circle m t)) := by
    have h₀ : Tendsto (fun r : ℝ => (r,t)) (𝓝[>] 0) (𝓝 (0,t)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have hu := (hc.powers.current_near t).self_of_nhds.continuousAt.tendsto.comp h₀
    change Tendsto (fun r => F r t) (𝓝[>] 0) (𝓝 (F 0 t)) at hu
    rw [current_zero,hc.pencil] at hu
    exact hu
  exact hf.eventually (hb.near (isOpen_lt continuous_const
    ((coordinate G.lo).continuous.mul (coordinate G.hi).continuous)) (by intro v hv; simpa using hv))

end Chain

end Graded
end ReturnLaws
