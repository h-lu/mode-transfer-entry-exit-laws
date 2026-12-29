module

public import Statement
public import Proofs.ShotResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Decay of the residual in fast time -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem Axes.residual_deriv (ha : S.Axes e d x) :
    HasDerivAt (S.residual e d)
      (S.D.fixed 0 (deriv (S.z e d) x) +
        (((S.D.p:ℝ)+1)*S.m e d x^S.D.p*deriv (S.m e d) x) • S.D.offset) x := by
  have h₁ := (hasDerivAt_const x (S.D.fixed 0)).clm_apply ha.z_deriv.differentiableAt.hasDerivAt
  have h₂ := (ha.m_deriv.differentiableAt.hasDerivAt.pow (S.D.p+1)).smul_const S.D.offset
  apply (h₁.fun_add h₂).congr_deriv
  simp

theorem Axes.drive (ha : S.Axes e d x) :
    e • deriv (S.residual e d) x - S.D.fixed x (S.residual e d x) =
    S.D.fixed 0 (e • deriv (S.z e d) x - S.residual e d x) +
      (((S.D.p:ℝ)+1)*S.m e d x^S.D.p*(e*deriv (S.m e d) x)) • S.D.offset := by
  rw [ha.residual_deriv.deriv,map_sub,map_smul,smul_add,smul_smul]
  unfold fixed
  module

namespace Shape
variable (h : S.Shape e d x r K L C)
include h

theorem m_velocity (ha : S.Axes e d x) (ht : S.D.Accurate e x η) (hm : S.m e d x ≤ η) :
    |e * deriv (S.m e d) x| ≤ (1+forcing K S.D.p) * η * S.m e d x := by
  have hk := h.box.pos
  have hp := h.m
  have hf := forcing_pos hk S.D.p
  have h₁ := (h.box.test _).trans ((mul_le_mul_of_nonneg_right
    (show K ≤ 1+K by linarith) (norm_nonneg _)).trans
      (h.box.force h.size (h.size.trans h.ball)))
  rw [pow_succ,← mul_assoc] at h₁
  rw [ha.m_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hp]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.power.trans hm) hf.le) hp.le)
  exact (add_le_add (mul_le_mul_of_nonneg_right ht.rate hp.le) h₂).trans_eq (by ring)

theorem drive (ha : S.Axes e d x) (ht : S.D.Accurate e x η) (hm : S.m e d x ≤ η) :
    ‖e • deriv (S.residual e d) x - S.D.fixed x (S.residual e d x)‖ ≤
      driveCost S.D K C * η * S.m e d x^(S.D.p+1) := by
  have hp := h.m
  rw [ha.drive]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < ((S.D.p:ℝ)+1)*S.m e d x^S.D.p)]
  have h₁ := ((S.D.fixed 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.defect ha ht hm) (norm_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.m_velocity ha ht hm) (by positivity : 0 ≤ ((S.D.p:ℝ)+1)*S.m e d x^S.D.p))
    (norm_nonneg S.D.offset)
  exact (add_le_add h₁ h₂).trans_eq (by unfold driveCost; ring)

end Shape


namespace Segment
variable (h : S.Segment a b e d r K L H)
include h

theorem guard : Guard (fun x => S.m e d x^(S.D.p+1)) a b e L :=
  guard_pow h.metric.2.1 h.start.m fun _ ht => (h.loose ht).m_slow (h.station _ ht) h.thin

theorem velocity (hη : 0 < η) (hm : K*S.δ ≤ η)
    (ht : ∀ t ∈ Icc x b, S.D.Accurate e t η) (hx : x ∈ Icc a b) (hf : tail L e x b ≤ η) :
    ‖e • deriv (S.z e d) b‖ ≤ velocityCost S.D K L (thickness K L H S.D.p) *
      η * S.m e d b^(S.D.p+1) := by
  let J := thickness K L H S.D.p
  have hb := right_mem_Icc.mpr hx.2
  have hs : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  have h₀ := h.shape hx
  have hk := h₀.box.pos
  have hl := h.metric.1.pos
  have hj : 0 < J := h₀.pos
  have hi := transient_nonneg S.D hj
  have hw := (h.metric.sub hs).transient (h.guard.sub hs) hi
    (mul_nonneg (drive_nonneg S.D hk hj) hη.le)
    h₀.residual_bound
    (fun _ hu => (h.station _ (hs hu)).axes.residual_deriv.differentiableAt)
    (fun _ hu => (h.shape (hs hu)).drive (h.station _ (hs hu)).axes (ht _ hu)
      ((h.weight (hs hu)).2.trans hm)) hb
  have hh := (h.shape (hs hb)).defect (h.station _ (hs hb)).axes (ht _ hb)
    ((h.weight (hs hb)).2.trans hm)
  have hpow := (pow_pos (h.sharp (hs hb)).m (S.D.p+1)).le
  have hw' := hw.trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hf (mul_nonneg hl.le hi)) le_rfl) hpow)
  apply (norm_le_norm_add_norm_sub' _ (S.residual e d b)).trans
  unfold velocityCost
  linarith only [hw',hh]

end Segment
end Shot
end ReturnLaws
