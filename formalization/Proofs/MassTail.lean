module

public import Statement
public import Proofs.MassMills

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Two tails of the cumulative mass and inversion at a positive level -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def divisor (S : Shot s) (x : ℝ) :=
  (S.D.n:ℝ)*S.D.p*|S.D.α| * |x|^(S.D.n-1)

def estimate (S : Shot s) (x : ℝ) := S.integrand x / S.divisor x

structure TailTest (S : Shot s) (C x : ℝ) : Prop where
  large : 1 ≤ |x|
  log : |Real.log (S.J x / S.estimate x)| ≤ C/|x|^S.D.n
  bound : S.J x ≤ 2*S.estimate x

theorem TailTest.mono (h : S.TailTest C x) (hle : C ≤ B) : S.TailTest B x :=
  ⟨h.large,h.log.trans (div_le_div_of_nonneg_right hle (by positivity)),h.bound⟩

namespace Stage
variable (h : S.Stage)
include h
open LaplaceTail

theorem prev : 0 < S.D.n-1 := by have := h.regular.order; omega
theorem succ : S.D.n-1+1 = S.D.n := Nat.sub_add_cancel h.n_pos
theorem succ_cast : ((S.D.n-1:ℕ):ℝ)+1 = (S.D.n:ℝ) := by
  exact_mod_cast h.succ

theorem divisor_pos (hx : 0 < |x|) : 0 < S.divisor x :=
  mul_pos (mul_pos (mul_pos h.n_cast h.p_cast) (abs_pos.mpr h.α_ne)) (pow_pos hx _)

theorem estimate_neg (hx : 0 < x) :
    S.estimate (-x) = lead (S.D.n-1) (β S.D) (-1) x := by
  rw [estimate,h.integrand_left,divisor,abs_neg,abs_of_pos hx,lead,kernel,h.succ,h.succ_cast,
    neg_one_mul,β,mul_assoc (S.D.n:ℝ) (S.D.p:ℝ)]

theorem estimate_pos (hn : Odd S.D.n) (hx : 0 < x) :
    S.estimate x = lead (S.D.n-1) (β S.D) 1 x := by
  rw [estimate,h.integrand_odd hn,divisor,abs_of_pos hx,lead,kernel,h.succ,h.succ_cast,
    one_mul,β,mul_assoc (S.D.n:ℝ) (S.D.p:ℝ)]

theorem left_tail : ∃ C > 0, ∀ᶠ x in atBot, S.TailTest C x := by
  have hd (x : ℝ) : HasDerivAt (fun t => S.J (-t))
      (-1 * kernel (S.D.n-1) (β S.D) (-1) x) x := by
    apply ((h.J_deriv (-x)).comp x (hasDerivAt_id' x).neg).congr_deriv
    rw [kernel,h.succ,neg_one_mul,neg_one_mul,mul_neg_one,h.integrand_left]
  obtain ⟨C,hC,hb⟩ := LaplaceTail.left h.β_pos h.prev hd (S.J_left.comp tendsto_neg_atTop_atBot)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually (log_error h.prev h.β_pos C hb),
    eventually_le_atBot (-1:ℝ)] with x h₀ hx
  have hx' : 0 < -x := by linarith
  change |Real.log (S.J (- -x) / lead (S.D.n-1) (β S.D) (-1) (-x))| ≤ _ ∧ _ at h₀
  rw [← h.estimate_neg hx',neg_neg,h.succ] at h₀
  refine ⟨by rw [abs_of_neg (by linarith : x < 0)]; linarith,?_,h₀.2⟩
  rw [abs_of_neg (by linarith : x < 0)]
  exact h₀.1

theorem right_tail (hn : Odd S.D.n) : ∃ C > 0, ∀ᶠ x in atTop, S.TailTest C x := by
  have hd (x : ℝ) : HasDerivAt S.J (1 * kernel (S.D.n-1) (β S.D) 1 x) x := by
    rw [one_mul,kernel,one_mul,h.succ,← h.integrand_odd hn]
    exact h.J_deriv _
  obtain ⟨C,hC,hb⟩ := LaplaceTail.right h.β_pos h.prev hd
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [log_error h.prev h.β_pos C hb,eventually_ge_atTop (1:ℝ)] with x h₀ hx
  have hx' := zero_lt_one.trans_le hx
  rw [← h.estimate_pos hn hx',h.succ] at h₀
  exact ⟨hx.trans (le_abs_self _),by rw [abs_of_pos hx']; exact h₀.1,h₀.2⟩


theorem both_tails : ∃ C > 0, (∀ᶠ x in atBot, S.TailTest C x) ∧
    (Odd S.D.n → ∀ᶠ x in atTop, S.TailTest C x) := by
  obtain ⟨A,hA,ha⟩ := h.left_tail
  by_cases hn : Odd S.D.n
  · obtain ⟨B,_,hb⟩ := h.right_tail hn
    exact ⟨max A B,hA.trans_le (le_max_left _ _),ha.mono fun _ hv => hv.mono (le_max_left _ _),
      fun _ => hb.mono fun _ hv => hv.mono (le_max_right _ _)⟩
  exact ⟨A,hA,ha,fun ho => False.elim (hn ho)⟩

theorem J_inv (hu : ∃ z, 1 < M*S.J z) : ∃ z, M*S.J z = 1 := by
  obtain ⟨v,hv⟩ := hu
  have hl := S.J_left.const_mul M
  rw [mul_zero] at hl
  obtain ⟨u,hu⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  exact intermediate_value_univ u v (continuous_const.mul h.J_cont)
    (show (1:ℝ) ∈ Icc (M*S.J u) (M*S.J v) from ⟨hu.le,hv.le⟩)

theorem solve (hM : 0 < S.G e d) (hup : Odd S.D.n ∨ 1 < S.G e d*S.Jinf) :
    S.G e d*S.J (S.root e d) = 1 := by
  apply Classical.epsilon_spec (p := fun t => S.G e d*S.J t = 1)
  apply h.J_inv
  rcases Nat.even_or_odd S.D.n with hn|hn
  · have hh := hup.resolve_left (Nat.not_odd_iff_even.mpr hn)
    exact (((h.J_limit hn).const_mul _).eventually (lt_mem_nhds hh)).exists
  · exact (((h.J_odd hn).const_mul_atTop hM).eventually (eventually_gt_atTop 1)).exists

theorem root_unique (hM : 0 < S.G e d) (hz : S.G e d*S.J (S.root e d) = 1)
    (hx : S.G e d*S.J x = 1) : x = S.root e d :=
  h.J_mono.injective (mul_left_cancel₀ hM.ne' (hx.trans hz.symm))

theorem mills (hM : 0 < S.G e d) (hz : S.G e d*S.J (S.root e d) = 1)
    (ht : S.TailTest C (S.root e d)) : S.Mills e d C := by
  have hp := h.divisor_pos (zero_lt_one.trans_le ht.large)
  have hj := h.J_pos (S.root e d)
  have hi := S.integrand_pos (S.root e d)
  have he := congrArg Real.log hz
  rw [Real.log_mul hM.ne' hj.ne',Real.log_one] at he
  have hl := ht.log
  rw [estimate,Real.log_div hj.ne' (div_pos hi hp).ne',Real.log_div hi.ne' hp.ne',
    integrand,Real.log_exp] at hl
  refine ⟨hM,hp,?_⟩
  rw [← abs_neg]
  convert hl using 2
  change -(_ + _ - Real.log (S.divisor (S.root e d))) = _
  linarith only [he]

end Stage
end Shot
end ReturnLaws
