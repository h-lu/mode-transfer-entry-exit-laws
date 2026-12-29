module

public import Statement
public import Proofs.GradeBump

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Paying for each full cell with the allowance in (6.7) -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}
open ReturnLaws.Graded

theorem partition {f : ℝ → ℝ} (hab : a ≤ b) (hd : 0 < d) (hK : 0 ≤ K)
    (h : OnPairs a b fun s t => t-s ≤ d →
      f t ≤ K * f s ∧ (t-s = d → f t ≤ f s)) :
    f b ≤ K * f a := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((b-a)/d)
  have hl := (div_lt_iff₀ hd).mp hj
  clear hj
  induction j generalizing a with
  | zero => rw [Nat.cast_zero,zero_mul] at hl; linarith
  | succ j ih =>
    by_cases hs : b-a ≤ d
    · exact (h _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab) hs).1
    have hx : a+d ≤ b := by linarith only [hs]
    have hu : a ≤ a+d := le_add_of_nonneg_right hd.le
    have he : a+d-a = d := by ring
    have h₁ := (h _ (left_mem_Icc.mpr hab) _ ⟨hu,hx⟩ he.le).2 he
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hK)
    refine ih hx (fun s hs t ht => h s ⟨hu.trans hs.1,hs.2⟩ t ht) ?_
    rw [Nat.cast_succ,add_mul,one_mul] at hl
    linarith only [hl]

theorem allowance_power (n : ℕ) (he : 0 < η) (hl : 0 < logScale η) :
    allowance n η ^ (n+1) = η*logScale η := by
  unfold allowance
  rw [one_div,← Nat.cast_add_one,Real.rpow_inv_natCast_pow (by positivity) (by omega)]

theorem price {P : ℝ} (he : 0 < η) (hl : 0 < logScale η) (hd : d = allowance n η)
    (hd' : d ≤ 1)  (hcost : P*K^(n-1) ≤ logScale η) :
    P*(K/d)^(n-1) ≤ 1/η := by
  have hp := hd.symm ▸ allowance_pos n he hl
  have hpow : η*logScale η ≤ d^(n-1) := by
    rw [← allowance_power n he hl,← hd]
    exact pow_le_pow_of_le_one hp.le hd' (by omega)
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) he,one_mul,mul_comm _ η]
  exact (mul_le_mul_of_nonneg_left hcost he.le).trans hpow


theorem discounted {f : ℝ → ℝ} (hab : a ≤ b) (he : 0 < η) (hl : 0 < logScale η)
    (hd : d = allowance n η) (hf : ∀ t ∈ Icc a b, 0 ≤ f t)
    (h : OnPairs a b fun s t => t-s ≤ d^n → f t ≤ 1/η * f s) :
    Real.exp (-d*(b-a)/η)*f b ≤ 1/η * f a := by
  have hp := hd.symm ▸ allowance_pos n he hl
  let v := fun x => Real.exp (-d*(x-a)/η)*f x
  have hv : v a = f a := by simp [v]
  change v b ≤ _
  rw [← hv]
  apply partition hab (pow_pos hp n) (by positivity)
  intro s hs t ht hst
  have hh : v t ≤ (Real.exp (-d*(t-s)/η)*(1/η))*v s := by
    unfold v
    rw [mul_assoc, mul_left_comm (1/η),← mul_assoc,← Real.exp_add,
      show -d*(t-s)/η + -d*(s-a)/η = -d*(t-a)/η by ring]
    exact mul_le_mul_of_nonneg_left (h s hs t ht hst) (Real.exp_pos _).le
  have hn : 0 ≤ v s := mul_nonneg (Real.exp_pos _).le (hf s hs)
  constructor
  · apply hh.trans
    apply mul_le_mul_of_nonneg_right _ hn
    apply mul_le_of_le_one_left (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sub_nonneg.mpr ht.1)) he.le)
  intro hfull
  have heq : -d*(t-s)/η = -logScale η := by
    rw [hfull,neg_mul,← pow_succ',hd,allowance_power n he hl,neg_div,mul_div_cancel_left₀ _ he.ne']
  rw [heq,Real.exp_neg,logScale,Real.exp_log (one_div_pos.mpr he),inv_mul_cancel₀
    (one_div_pos.mpr he).ne',one_mul] at hh
  exact hh

end Frozen
end ReturnLaws
