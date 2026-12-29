module

public import Statement
public import Proofs.PhysicalAbsorb

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Restoring the original basis and the prescribed physical rank-one map -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

theorem unframe_line (G : Graded n g 0) (u v : ℝ) :
    G.R 0 v * G.transferLine u v * (G.R 0 u).inverse = G.Tstar 0 u v := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [Tstar,transferLine,pad,column,row,groupLine,mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply,outer,ContinuousLinearMap.smulRight_apply,map_smul]

theorem frame_shift {A U B V X : Op n}
    (ha : Near A B e C) (hu : Near U V e C) (hx : ‖X‖ ≤ M) :
    ‖A*X*U - B*X*V‖ ≤ 2*C^2*M*e := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B*X*U) _).trans
  rw [← sub_mul,← sub_mul,← mul_sub]
  exact (add_le_add (Window.triple ha.diff hx hu.now) (Window.triple ha.base hx hu.diff)).trans_eq
    (by ring)

namespace OrderData
variable (H : G.OrderData J a b S.e C)
include H

theorem identity (hs : G.Short k a b) (hu : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    G.V S (G.rate J S) t s =
      G.movingBasis J S.e t * G.movedFlow J S.e t s * (G.movingBasis J S.e s).inverse := by
  rw [V,show S.ξ = 0 from Subsingleton.elim _ _]
  have he : G.rate J S = G.principalRate J S.e := by
    unfold rate principalRate
    rw [show S.ξ = 0 from Subsingleton.elim _ _]
    rfl
  rw [he,H.restore hs hu ht]

theorem unframe (hs : G.Short k a b) (hi : Icc u v ⊆ Icc a b) (ht : u ≤ v)
    (hM : 0 < M) (hm : G.MapControl k J ws S u v M (G.movedFlow J S.e) (G.transferLine u v)) :
    G.MapControl k J ws S u v (3*C^2*M) (G.V S (G.rate J S)) (G.Tstar 0 u v) := by
  have ha := hm.tiny.pos
  have hu := hi (left_mem_Icc.mpr ht)
  have hv := hi (right_mem_Icc.mpr ht)
  have hc : C*M*C ≤ 3*C^2*M := by nlinarith [mul_nonneg (sq_nonneg C) hM.le]
  have hl := (H.bases u hu).2
  have hr := (H.bases v hv).1
  refine ⟨hm.tiny,?_,?_,?_⟩
  · intro s h₁ t h₂
    have hs' := hi h₁
    have ht' := hi ⟨h₁.1.trans h₂.1,h₂.2⟩
    rw [H.identity hs hs' ht']
    apply (Window.triple (H.bases _ ht').1.now (hm.pairs s h₁ t h₂) (H.bases _ hs').2.now).trans
    convert mul_le_mul_of_nonneg_right hc (zero_le_one.trans (hm.tiny.window_large k)) using 1
    ring
  · rw [H.identity hs hu hv]
    apply (Window.triple hr.now hm.complete hl.now).trans
    convert mul_le_mul_of_nonneg_right hc (pow_pos ha (k-1)).le using 1
    ring
  intro p hp
  rw [H.identity hs hu hv,← unframe_line]
  have hd := frame_shift hr hl hm.complete
  have hb := Window.triple hr.base (hm.error p hp) hl.base
  rw [mul_sub,sub_mul,op_mul_smul,op_smul_mul] at hb
  have he := hd.trans (mul_le_mul_of_nonneg_left hm.tiny.e_eta
    (by positivity : 0 ≤ 2*C^2*(M*S.α^(k-1))))
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hb)).trans_eq (by ring)

end OrderData

end Graded
end ReturnLaws
