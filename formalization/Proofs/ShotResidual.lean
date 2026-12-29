module

public import Statement
public import Proofs.StableTransient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The first correction to the complementary component -/

set_option synthInstance.maxHeartbeats 160000
namespace Feedback
variable {s j p i : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {η : ℝ}

def offset (D : Feedback s) :=
  D.homogeneous D.P.b (D.r₀ D.P.b) 0 - D.c • D.r₀ D.P.b

def term (D : Feedback s) (e x : ℝ) := D.P.proj e x (D.homogeneous x (D.P.unit e x) e)

def turn (D : Feedback s) (e x : ℝ) :=
  D.P.A e x (D.P.unit e x) - D.P.linearRate e x • D.P.unit e x

structure Accurate (D : Feedback s) (e x η : ℝ) : Prop where
  matrix : ‖D.P.damper e x - D.fixed 0‖ ≤ η
  source : ‖D.term e x - D.offset‖ ≤ η
  rate : |D.P.linearRate e x| ≤ η
  coeff : |D.projected e x - D.c| ≤ η

theorem Admissible.accurate (h : D.Admissible fromU) (hη : 0 < η) :
    ∀ᶠ z in tube D.P.b, D.Accurate z.1 z.2 η := by
  have ht : Tendsto (fun z => D.term z.1 z.2) (tube D.P.b) (𝓝 D.offset) :=
    h.homogeneous_limit.sub (h.projected_limit.smul h.unit_limit)
  filter_upwards [h.damper_limit.eventually (Metric.ball_mem_nhds _ hη),
    ht.eventually (Metric.ball_mem_nhds _ hη),
    h.rate.eventually (Metric.ball_mem_nhds _ hη),
    h.projected_limit.eventually (Metric.ball_mem_nhds _ hη)] with z h₁ h₂ h₃ h₄
  simp only [sub_zero,dist_eq_norm] at h₁ h₂ h₃ h₄
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem Admissible.tight (h : D.Admissible fromU) (hη : 0 < η) :
    ∀ᶠ z in tube D.P.b, |D.P.linearRate z.1 z.2| ≤ η ∧ ‖D.turn z.1 z.2‖ ≤ η := by
  filter_upwards [h.rate.eventually (Metric.ball_mem_nhds _ hη),
    h.turn_limit.eventually (Metric.ball_mem_nhds _ hη)] with z h₁ h₂
  simp only [dist_eq_norm,sub_zero] at h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

end Feedback

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

/-- The expression that vanishes at complementary equilibrium to leading order. -/
def residual (S : Shot s) (e d x : ℝ) :=
  S.D.fixed 0 (S.z e d x) + S.m e d x^(S.D.p+1) • S.D.offset

def transientCost (D : Feedback s) (C : ℝ) := ‖D.fixed 0‖ * C + ‖D.offset‖

def defectCost (K C : ℝ) (p : ℕ) := C + (1+K)*colCost K C p + 1

def driveCost (D : Feedback s) (K C : ℝ) :=
  ‖D.fixed 0‖ * defectCost K C D.p + ((D.p:ℝ)+1)*(1+forcing K D.p)*‖D.offset‖

def velocityCost (D : Feedback s) (K L C : ℝ) :=
  L * transientCost D C + gain L * driveCost D K C + defectCost K C D.p


theorem defect_pos (hk : 0 < K) (hc : 0 < C) (p : ℕ) : 0 < defectCost K C p := by
  have := colCost_pos hk hc p
  unfold defectCost
  positivity

theorem drive_nonneg (D : Feedback s) (hk : 0 < K) (hc : 0 < C) :
    0 ≤ driveCost D K C := by
  have := defect_pos hk hc D.p
  have := forcing_pos hk D.p
  unfold driveCost
  positivity

theorem transient_nonneg (D : Feedback s) (hc : 0 < C) : 0 ≤ transientCost D C := by
  unfold transientCost
  positivity

theorem velocity_pos (D : Feedback s) (hk : 0 < K) (hl : 0 < L) (hc : 0 < C) :
    0 < velocityCost D K L C := by
  have := drive_nonneg D hk hc
  have := transient_nonneg D hc
  have := defect_pos hk hc D.p
  have := gain_pos hl
  unfold velocityCost
  positivity

theorem Axes.velocity (h : S.Axes e d x) :
    e • deriv (S.z e d) x = S.D.P.damper e x (S.z e d x) +
      S.D.P.proj e x (S.source e d x) := by
  rw [h.z_deriv.deriv,smul_smul,mul_one_div_cancel h.line.pos.ne',one_smul]

namespace Shape
variable (h : S.Shape e d x r K L C)
include h

theorem residual_bound :
    ‖S.residual e d x‖ ≤ transientCost S.D C * S.m e d x^(S.D.p+1) := by
  apply (norm_add_le _ _).trans
  have hh := ((S.D.fixed 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h.sharp.col (norm_nonneg _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos h.m _),transientCost]
  exact (add_le_add hh le_rfl).trans_eq (by ring)

theorem defect (ha : S.Axes e d x) (ht : S.D.Accurate e x η) (hm : S.m e d x ≤ η) :
    ‖e • deriv (S.z e d) x - S.residual e d x‖ ≤
      defectCost K C S.D.p * η * S.m e d x^(S.D.p+1) := by
  have hk := h.box.pos
  have hc := h.pos
  have hp := h.m
  have he := hp.trans_le hm
  have h₁ := ((S.D.P.damper e x - S.D.fixed 0).le_opNorm _).trans
    (mul_le_mul ht.matrix h.sharp.col (norm_nonneg _) he.le)
  have h₂ := (h.box.proj _).trans (mul_le_mul_of_nonneg_left h.main (by positivity))
  have hcc := colCost_pos hk hc S.D.p
  rw [pow_succ _ (S.D.p+1)] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) hcc.le) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left ht.source (pow_pos h.m (S.D.p+1)).le
  have hh := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂'))
    (show ‖S.m e d x^(S.D.p+1) • (S.D.term e x - S.D.offset)‖ ≤ S.m e d x^(S.D.p+1)*η by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos h.m _)]
      exact h₃))
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by unfold defectCost; ring))
  congr 1
  rw [ha.velocity,residual,sub_apply]
  simp only [Contact.proj,term,leading,map_sub,map_smul,smul_sub,smul_smul]
  module

end Shape
end Shot
end ReturnLaws
