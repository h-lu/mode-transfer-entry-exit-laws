module

public import Statement
public import Proofs.TerminalGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The physical weight, the normalized leading row and the moving complement -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}



def logWeight (P : Passage n d m) (e χ x : ℝ) :=
  P.action e P.u + χ + ∫ t in P.u..x, P.ν t

def inverseWeight (P : Passage n d m) (e χ x : ℝ) := Real.exp (-P.logWeight e χ x / e)

def profile (P : Passage n d m) (e χ : ℝ) (Y : ℝ → Vec n) :=
  weighted e (P.logWeight e χ) Y

def component (P : Passage n d m) (e χ : ℝ) (Y : ℝ → Vec n) (x : ℝ) :=
  P.inverseWeight e χ x * P.l x (Y x)

def remainderCol (P : Passage n d m) (Y : ℝ → Vec n) (x : ℝ) := P.complement x (Y x)

theorem weight_pos (P : Passage n d m) (e χ x : ℝ) : 0 < P.weight e χ x := Real.exp_pos _

theorem inverse_pos (P : Passage n d m) (e χ x : ℝ) : 0 < P.inverseWeight e χ x := Real.exp_pos _

theorem reciprocal (P : Passage n d m) (e χ x : ℝ) :
    P.inverseWeight e χ x = (P.weight e χ x)⁻¹ := by
  rw [inverseWeight,neg_div,Real.exp_neg]
  rfl

theorem profile_norm (P : Passage n d m) (e χ : ℝ) (Y : ℝ → Vec n) (x : ℝ) :
    ‖P.profile e χ Y x‖ = P.inverseWeight e χ x * ‖Y x‖ := weighted_norm ..

theorem from_profile (P : Passage n d m) (e χ : ℝ) (Y : ℝ → Vec n) (x : ℝ) :
    ‖Y x‖ = P.weight e χ x * ‖P.profile e χ Y x‖ := unweight e (P.logWeight e χ) Y x

theorem recover_profile (P : Passage n d m) (e χ : ℝ) (Y : ℝ → Vec n) (x : ℝ) :
    P.profile e χ Y x =
      P.component e χ Y x • P.r x + P.profile e χ (P.remainderCol Y) x := by
  change P.inverseWeight e χ x • Y x = (P.inverseWeight e χ x * P.l x (Y x)) • P.r x +
    P.inverseWeight e χ x • (Y x - P.l x (Y x) • P.r x)
  rw [smul_sub,smul_smul,add_sub_cancel]

theorem profile_iff (P : Passage n d m) (e χ : ℝ) (Y : ℝ → Vec n) (x : ℝ) :
    ‖P.profile e χ Y x‖ ≤ 1 ↔ ‖Y x‖ ≤ P.weight e χ x := by
  rw [profile_norm,reciprocal,inv_mul_le_iff₀ (P.weight_pos ..),mul_one]

theorem profile_sub (P : Passage n d m) (e χ : ℝ) (Y V : ℝ → Vec n) (x : ℝ) :
    P.profile e χ (Y-V) x = P.profile e χ Y x - P.profile e χ V x := smul_sub ..

theorem Admissible.profile_size (h : P.Admissible γ) (ht : t ∈ Icc P.u P.v) :
    ‖P.profile e χ Y t‖ ≤ |P.component e χ Y t| + ‖P.profile e χ (P.remainderCol Y) t‖ := by
  rw [recover_profile]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,(h.spectral ht).2.2,mul_one,Real.norm_eq_abs]

theorem Admissible.logWeight_diff (h : P.Admissible γ)
    (hs : s ∈ Icc P.u P.v) (ht : t ∈ Icc P.u P.v) :
    P.logWeight e χ t - P.logWeight e χ s = ∫ x in s..t, P.ν x := by
  have hi := h.nu_cont
  rw [logWeight,logWeight,add_sub_add_left_eq_sub,sub_eq_iff_eq_add',
    intervalIntegral.integral_add_adjacent_intervals
      ((hi.mono (uIcc_subset_Icc h.u_mem hs)).intervalIntegrable)
      ((hi.mono (uIcc_subset_Icc hs ht)).intervalIntegrable)]

theorem Admissible.inverse_deriv (h : P.Admissible γ) (ht : t ∈ Icc P.u P.v) :
    HasDerivWithinAt (P.inverseWeight e χ) (P.inverseWeight e χ t * (-P.ν t/e)) (Icc P.u P.v) t :=
  ((((Volterra.primitive h.nu_cont h.u_mem ht).const_add
    (P.action e P.u + χ)).neg.div_const e).exp)

theorem Admissible.profile_cont (h : P.Admissible γ) (e χ : ℝ) (hy : ContinuousOn Y (Icc P.u P.v)) :
    ContinuousOn (P.profile e χ Y) (Icc P.u P.v) :=
  (show ContinuousOn (P.inverseWeight e χ) (Icc P.u P.v) from
    fun _ ht => (h.inverse_deriv ht).continuousWithinAt).smul hy

theorem Admissible.component_cont (h : P.Admissible γ) (e χ : ℝ) (hy : ContinuousOn Y (Icc P.u P.v)) :
    ContinuousOn (P.component e χ Y) (Icc P.u P.v) :=
  (show ContinuousOn (P.inverseWeight e χ) (Icc P.u P.v) from
    fun _ ht => (h.inverse_deriv ht).continuousWithinAt).mul
    ((show ContinuousOn P.l (Icc P.u P.v) from
      fun _ ht => (h.entry.row.at_point (h.entry.finish ht)).continuousAt.continuousWithinAt).clm_apply hy)

end Passage
end ReturnLaws
