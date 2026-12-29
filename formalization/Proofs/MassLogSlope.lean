module

public import Statement
public import Proofs.MassHeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform lower bound on the logarithmic derivative up to the return regime -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

def logWeight (S : Shot s) (x : ℝ) := 1 + |x|^(S.D.n-1)

theorem logWeight_ge (S : Shot s) (x : ℝ) : 1 ≤ S.logWeight x :=
  le_add_of_nonneg_right (by positivity)

theorem logWeight_pos (S : Shot s) (x : ℝ) : 0 < S.logWeight x :=
  zero_lt_one.trans_le (S.logWeight_ge _)

theorem logWeight_close (S : Shot s) (hx : |x-y| ≤ 1) :
    S.logWeight x ≤ (1+2^(S.D.n-1)) * S.logWeight y := by
  have hh := (abs_sub_le x y 0)
  rw [sub_zero,sub_zero] at hh
  have hp : (1:ℝ) ≤ 2^(S.D.n-1) := one_le_pow₀ (by norm_num)
  unfold logWeight
  rw [mul_add,mul_one]
  rcases le_total |y| 1 with h|h
  · have hm := pow_le_pow_left₀ (abs_nonneg x) (by linarith : |x| ≤ 2) (S.D.n-1)
    exact (add_le_add le_rfl hm).trans (le_add_of_nonneg_right (by positivity))
  · apply add_le_add (by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (2:ℝ)^(S.D.n-1) ≤ 1+2^(S.D.n-1) by linarith) (by positivity))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _


def inverseSlope (S : Shot s) (x : ℝ) := S.logWeight x * S.J x / S.integrand x

theorem TailTest.slope (ht : S.TailTest C x) (h : S.Stage) :
    S.inverseSlope x ≤ 4/((S.D.n:ℝ)*S.D.p*|S.D.α|) := by
  have hk := mul_pos (mul_pos h.n_cast h.p_cast) (abs_pos.mpr h.α_ne)
  have hp := one_le_pow₀ ht.large (n := S.D.n-1)
  have h₁ : S.logWeight x ≤ 2*|x|^(S.D.n-1) := by unfold logWeight; linarith
  have h₂ := mul_le_mul h₁ ht.bound (h.J_pos x).le (by positivity)
  apply (div_le_div_of_nonneg_right h₂ (S.integrand_pos x).le).trans_eq
  have hi := S.integrand_pos x
  have hv := zero_lt_one.trans_le ht.large
  unfold estimate divisor
  have := h.n_cast
  have := h.p_cast
  have := abs_pos.mpr h.α_ne
  field_simp
  norm_num

namespace Stage
variable (h : S.Stage)
include h

theorem slope_bound (u : ℝ) :
    ∃ K > 0, ∀ x : ℝ, Odd S.D.n ∨ x ≤ u → S.inverseSlope x ≤ K := by
  obtain ⟨C,_,hl,hr⟩ := h.both_tails
  obtain ⟨a,ha⟩ := eventually_atBot.1 hl
  have hn : ∃ b, ∀ x ≥ b, Odd S.D.n ∨ x ≤ u → S.TailTest C x := by
    by_cases hg : Odd S.D.n
    · obtain ⟨b,hb⟩ := eventually_atTop.1 (hr hg)
      exact ⟨b,fun _ hx _ => hb _ hx⟩
    exact ⟨u+1,fun _ hx hh => False.elim (by linarith only [hx,hh.resolve_left hg])⟩
  obtain ⟨b,hb⟩ := hn
  have hc : Continuous S.inverseSlope :=
    ((continuous_const.add (continuous_id'.abs.pow _)).mul h.J_cont).div S.integrand_cont
      (fun _ => (S.integrand_pos _).ne')
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc a b))
  let R := 4/((S.D.n:ℝ)*S.D.p*|S.D.α|)
  refine ⟨max 1 (max M R),one_pos.trans_le (le_max_left _ _),?_⟩
  intro x hx
  apply le_trans _ (le_max_right _ _)
  rcases le_total x a with hh|hh
  · exact (TailTest.slope (ha x hh) h).trans (le_max_right _ _)
  rcases le_total b x with ht|ht
  · exact (TailTest.slope (hb x ht hx) h).trans (le_max_right _ _)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((hm _ ⟨hh,ht⟩).trans (le_max_left _ _)))

theorem log_deriv (x : ℝ) :
    HasDerivAt (fun t => Real.log (S.J t)) (S.integrand x / S.J x) x :=
  (h.J_deriv _).log (h.J_pos _).ne'


theorem chord (x y : ℝ) :
    ∃ z ∈ uIcc x y, S.logWeight z * |x-y| =
      S.inverseSlope z * |Real.log (S.J x) - Real.log (S.J y)| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [uIcc_comm,abs_sub_comm x,abs_sub_comm (Real.log (S.J x))]
    exact this _ _ (le_of_not_ge hxy)
  rw [uIcc_of_le hxy]
  rcases hxy.eq_or_lt with rfl|hlt
  · exact ⟨x,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (S.J t))
    (fun t => S.integrand t/S.J t) hlt
    (fun _ _ => (h.log_deriv _).continuousAt.continuousWithinAt)
    (fun t _ => h.log_deriv t)
  have hh := (eq_div_iff (sub_pos.mpr hlt).ne').mp he
  have hi := S.integrand_pos z
  have hj := h.J_pos z
  refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
  rw [abs_sub_comm x,abs_sub_comm (Real.log (S.J x)),← hh,abs_mul,
    abs_of_pos (div_pos hi hj),inverseSlope]
  field_simp

theorem inverse_bound (hk : 0 < K)
    (hb : ∀ z ∈ uIcc x y, S.inverseSlope z ≤ K)
    (hlog : |Real.log (S.J x) - Real.log (S.J y)| ≤ r) (hr : K*r ≤ 1) :
    |x-y| ≤ ((1+2^(S.D.n-1))*K*r)/S.logWeight y := by
  obtain ⟨z,hz,he⟩ := h.chord x y
  have hh := he.le.trans (mul_le_mul (hb _ hz) hlog (abs_nonneg _) hk.le)
  have hxy := (le_mul_of_one_le_left (abs_nonneg _) (S.logWeight_ge z)).trans (hh.trans hr)
  have hy : |y-z| ≤ 1 := by
    apply le_trans _ hxy
    rcases le_total x y with h₀|h₀
    · rw [uIcc_of_le h₀] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr h₀)]
      linarith only [hz.1]
    rw [uIcc_of_ge h₀] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith only [hz.2]
  rw [le_div_iff₀ (S.logWeight_pos y),mul_comm _ (S.logWeight y)]
  apply (mul_le_mul_of_nonneg_right (S.logWeight_close hy) (abs_nonneg _)).trans
  rw [mul_assoc,mul_assoc _ K]
  exact mul_le_mul_of_nonneg_left hh (by positivity)


theorem margin {κ : ℝ} (hκ : 0 < κ) :
    ∃ K > 0, ∀ M > 0, (Odd S.D.n ∨ (Even S.D.n ∧ 1+κ ≤ M*S.Jinf)) →
      ∀ z, M*S.J z ≤ 1+κ/2 → S.inverseSlope z ≤ K := by
  rcases Nat.even_or_odd S.D.n with hn|hn
  · have hm : (1+κ/2)*S.Jinf < (1+κ)*S.Jinf :=
      mul_lt_mul_of_pos_right (by linarith) (h.Jinf_pos hn)
    obtain ⟨u,hu⟩ := (((h.J_limit hn).const_mul _).eventually (lt_mem_nhds hm)).exists
    obtain ⟨K,hK,hg⟩ := h.slope_bound u
    refine ⟨K,hK,?_⟩
    intro M hM hr z hz
    have hb := (hr.resolve_left (Nat.not_odd_iff_even.mpr hn)).2
    apply hg _ ∘ Or.inr
    by_contra! h₀
    have h₁ := mul_le_mul_of_nonneg_right hz (h.Jinf_pos hn).le
    have h₂ := mul_le_mul_of_nonneg_right hb (h.J_pos u).le
    have h₃ := mul_lt_mul_of_pos_left (h.J_mono h₀) (mul_pos hM (h.Jinf_pos hn))
    linarith only [hu,h₁,h₂,h₃]
  obtain ⟨K,hK,hg⟩ := h.slope_bound 0
  exact ⟨K,hK,fun _ _ _ _ _ => hg _ (.inl hn)⟩

theorem invert_mass {κ : ℝ} (hκ : 0 < κ) :
    ∃ K > 0, ∃ ρ > 0, ∀ M > 0, (Odd S.D.n ∨ (Even S.D.n ∧ 1+κ ≤ M*S.Jinf)) →
      ∀ x y r, M*S.J y = 1 → |M*S.J x - 1| ≤ r → r ≤ ρ →
        |x-y| ≤ K*r/S.logWeight y := by
  obtain ⟨K,hK,hb⟩ := h.margin hκ
  let ρ := min (min (1/2) (κ/2)) (1/(2*K))
  refine ⟨(1+2^(S.D.n-1))*K*2,by positivity,ρ,by unfold ρ; positivity,?_⟩
  intro M hM hr x y r he hl hs
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := le_min_iff.mp hs |>.imp_left le_min_iff.mp
  have h₄ : ∀ z ∈ uIcc x y, S.inverseSlope z ≤ K := by
    intro z hz
    apply hb M hM hr
    rcases le_max_iff.mp hz.2 with h₀|h₀
    · apply (mul_le_mul_of_nonneg_left (h.J_mono.monotone h₀) hM.le).trans
      linarith only [h₂,(abs_le.mp hl).2]
    apply (mul_le_mul_of_nonneg_left (h.J_mono.monotone h₀) hM.le).trans
    linarith only [he,hκ]
  have h₅ := (ScaleLimit.log_near h₁ hl).2
  have h₆ := congrArg Real.log he
  rw [Real.log_mul hM.ne' (h.J_pos _).ne',Real.log_one] at h₆
  rw [Real.log_mul hM.ne' (h.J_pos _).ne',show Real.log M = -Real.log (S.J y) by
    linarith only [h₆],neg_add_eq_sub] at h₅
  rw [mul_assoc _ 2 r]
  exact h.inverse_bound hK h₄ h₅ (by linarith only [(le_div_iff₀ (by positivity)).mp h₃])

end Stage
end Shot
end ReturnLaws
