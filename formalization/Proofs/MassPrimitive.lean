module

public import Statement
public import Proofs.MassStock

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The primitive for the nonlinear error in Appendix I -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def powerWeight (S : Shot s) (x : ℝ) := x ^ (-(S.D.p:ℝ)⁻¹)
def exponent (S : Shot s) := 1-(S.D.p:ℝ)⁻¹
def primitive (S : Shot s) (x : ℝ) :=
  if S.D.p = 1 then Real.log x else x^S.exponent / S.exponent
def surcharge (S : Shot s) (x : ℝ) :=
  1 + if S.D.p = 1 then |Real.log x| else 0
def budget (S : Shot s) :=
  if S.D.p = 1 then 3+((S.D.n-1:ℕ):ℝ) else (3:ℝ)^S.exponent / S.exponent

theorem surcharge_ge (S : Shot s) (x : ℝ) : 1 ≤ S.surcharge x :=
  le_add_of_nonneg_right (by split <;> positivity)

namespace Stage
variable (h : S.Stage)
include h

theorem exponent_pos (hp : S.D.p ≠ 1) : 0 < S.exponent := by
  have hl : 1 < (S.D.p:ℝ) := by exact_mod_cast ((show 1 ≤ S.D.p from h.p_pos).lt_of_ne (Ne.symm hp))
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hl)

theorem budget_pos : 0 < S.budget := by
  unfold budget
  split
  · positivity
  next hp => exact div_pos (by positivity) (h.exponent_pos hp)

theorem primitive_deriv (hx : 0 < x) : HasDerivAt S.primitive (S.powerWeight x) x := by
  unfold primitive powerWeight
  split
  next hp =>
    simpa only [hp,Nat.cast_one,inv_one,Real.rpow_neg_one] using Real.hasDerivAt_log hx.ne'
  next hp =>
    have hh := (((hasDerivAt_id' x).rpow_const (p := S.exponent)
      (.inl hx.ne')).div_const S.exponent)
    rw [one_mul,mul_div_cancel_left₀ _ (h.exponent_pos hp).ne',
      show S.exponent-1 = -(S.D.p:ℝ)⁻¹ by unfold exponent; ring] at hh
    exact hh

theorem primitive_cost (hr : 0 < r) (hy : r^(S.D.n-1) ≤ y) (hx : x ∈ Ioc 0 3) :
    S.primitive x-S.primitive y ≤ S.budget*S.surcharge r := by
  have hy' := (pow_pos hr _).trans_le hy
  by_cases hp : S.D.p = 1
  · simp only [primitive,budget,surcharge,ite_eq_left hp]
    have hu := Real.log_le_log (pow_pos hr _) hy
    rw [Real.log_pow] at hu
    linarith only [hu,Real.log_le_sub_one_of_pos hx.1,hx.2,abs_nonneg (Real.log r),
      mul_le_mul_of_nonneg_left (neg_le_abs (Real.log r))
        (Nat.cast_nonneg (α := ℝ) (S.D.n-1)),Nat.cast_nonneg (α := ℝ) (S.D.n-1)]
  simp only [primitive,budget,surcharge,ite_eq_right hp,add_zero,mul_one]
  have hq := h.exponent_pos hp
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.1.le hx.2 hq.le) hq.le)

theorem weight_pow (hx : 0 < x) :
    S.powerWeight x ^ S.D.p = x⁻¹ := by
  rw [powerWeight,← Real.rpow_mul_natCast hx.le,neg_mul,inv_mul_cancel₀ h.p_cast.ne',
    Real.rpow_neg_one]

end Stage

def shifted (S : Shot s) (e d t : ℝ) := S.stock e d t + S.length e d^(S.D.n-1)
def branchFactor (S : Shot s) (e d K L B : ℝ) :=
  (S.innerCost K L B+1)*S.length e d^S.power

namespace Band
variable (h : S.Band T e d C ξ K L B)
include h

theorem branch_pos : 0 < S.branchFactor e d K L B :=
  mul_pos (add_pos h.inner_pos one_pos) h.scale.branch

theorem shift_bounds (hu : S.StopAt e d u) (ht : t ∈ Icc (-S.T₁) u) :
    S.length e d^(S.D.n-1) ≤ S.shifted e d t ∧ S.shifted e d t ∈ Ioc 0 3 := by
  have hs := h.stock_range hu ht
  exact ⟨le_add_of_nonneg_left hs.1.le,add_pos hs.1 (pow_pos h.scale.pos _),
    by unfold shifted; linarith only [hs.2,h.scale.prev_le,h.scale.small]⟩

theorem projected_power (hu : S.StopAt e d u) (ht : t ≤ u) (hw : |t| ≤ B*S.length e d) :
    S.m e d (S.D.X t)^S.D.p * S.shifted e d t ≤
      (S.innerCost K L B+1)*S.length e d^(S.D.n-1) := by
  have ha := (h.toComparison.balance hu ⟨(h.mem hw).1,ht⟩).data.amplitude
  rw [shifted,mul_add,stock,W,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ ha.1.ne'),
    add_mul,one_mul]
  exact add_le_add (h.size_inner hu ht hw)
    (mul_le_of_le_one_left (pow_pos h.scale.pos _).le (pow_le_one₀ ha.1.le ha.2))

theorem projected (hu : S.StopAt e d u) (ht : t ≤ u) (hw : |t| ≤ B*S.length e d) :
    S.m e d (S.D.X t) ≤ S.branchFactor e d K L B * S.powerWeight (S.shifted e d t) := by
  have hp := (h.shift_bounds hu ⟨(h.mem hw).1,ht⟩).2.1
  have hx := h.branch_pos
  have hn := h.stage.p_pos.ne'
  have hv : 0 < S.powerWeight (S.shifted e d t) := Real.rpow_pos_of_pos hp _
  apply le_of_pow_le_pow_left₀ hn (mul_pos hx hv).le
  rw [mul_pow,h.stage.weight_pow hp,← div_eq_mul_inv,le_div_iff₀ hp,branchFactor,
    mul_pow,h.stage.power_mul h.scale.pos.le]
  apply (h.projected_power hu ht hw).trans
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (le_add_of_nonneg_left h.inner_pos.le) hn)
    (pow_pos h.scale.pos _).le

end Band
end Shot
end ReturnLaws
