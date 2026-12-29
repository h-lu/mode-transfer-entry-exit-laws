module

public import Statement
public import Proofs.ContactStationary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Selection and separation of the least real power root -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}
variable {H : ℝ}

theorem odd_power (hn : Odd n) (y : ℝ) : ∃ t : ℝ, t^n = y := by
  have hn₀ : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  rcases le_total 0 y with h|h
  · exact ⟨_,Real.rpow_inv_natCast_pow h hn₀⟩
  refine ⟨-((-y)^((n:ℝ)⁻¹)),?_⟩
  rw [hn.neg_pow,Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) hn₀,neg_neg]

theorem Regular.least_power (h : P.Regular n) (he : 0 < e) (hH : H ≠ 0)
    (hs : Odd n ∨ (Even n ∧ 0 < H)) :
    ∃ t ≠ 0, IsLeast {s : ℝ | P.α n*s^n = -e*H} t ∧ (Even n → t < 0) := by
  have hn : n ≠ 0 := by have := h.order; omega
  have heq (t : ℝ) : P.α n*t^n = -e*H ↔ t^n = -e*H/P.α n :=
    by rw [eq_div_iff h.leading,mul_comm]
  have hne (t : ℝ) (ht : P.α n*t^n = -e*H) : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hn,mul_zero] at ht
    exact mul_ne_zero (neg_ne_zero.mpr he.ne') hH ht.symm
  rcases hs with ho|⟨hv,hp⟩
  · obtain ⟨x,hx⟩ := odd_power ho (-e*H/P.α n)
    have hh := (heq x).mpr hx
    refine ⟨x,hne x hh,⟨hh,?_⟩,?_⟩
    · intro y hy
      exact (ho.pow_injective (hx.trans ((heq y).mp hy).symm)).le
    intro hv
    exact (Nat.not_even_iff_odd.mpr ho hv).elim
  let y := -e*H/P.α n
  have hy : 0 < y := div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr he) hp) (h.negative hv)
  let x := y^((n:ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos hy _
  have hx' : x^n = y := Real.rpow_inv_natCast_pow hy.le hn
  refine ⟨-x,(neg_lt_zero.mpr hx).ne,⟨(heq _).mpr ((hv.neg_pow _).trans hx'),?_⟩,
    fun _ => neg_lt_zero.mpr hx⟩
  intro z hz
  have h₁ : |z|^n = x^n := (hv.pow_abs _).trans (((heq z).mp hz).trans hx'.symm)
  exact (abs_le.mp (le_of_pow_le_pow_left₀ hn hx.le h₁.le)).1

theorem power_abs (he : 0 < e) (ht : P.α n*t^n = -e*H) :
    |P.α n| * |t|^n = e*|H| := by
  rw [← abs_pow,← abs_mul,ht,abs_mul,abs_neg,abs_of_pos he]

theorem Regular.power_inside (h : P.Regular n) (he : 0 < e) (hT : 0 < T)
    (hh : |e*H| < |P.α n| * T^n) (ht : P.α n*t^n = -e*H) : t ∈ Ioo (-T) T := by
  rw [abs_mul,abs_of_pos he,← power_abs he ht] at hh
  exact abs_lt.mp (lt_of_pow_lt_pow_left₀ n hT.le
    ((mul_lt_mul_iff_right₀ (abs_pos.mpr h.leading)).mp hh))


def separation (P : Contact d) (n : ℕ) (M : ℝ) :=
  max 1 ((2*M)^n/|P.α n|)

theorem Regular.power_ratio (h : P.Regular n) (he : 0 < e)
    (hh : P.separation n M*zeta n e < |H|) (ht : P.α n*t^n = -e*H) :
    2*M*|t/H| ≤ 1 := by
  have hn := h.order
  have ha := abs_pos.mpr h.leading
  let K := P.separation n M
  have hK : 1 ≤ K := le_max_left _ _
  have hk := zero_lt_one.trans_le hK
  have hH := (mul_pos hk (zeta_pos n he)).trans hh
  have hh' := pow_le_pow_left₀ (mul_pos hk (zeta_pos n he)).le hh.le (n-1)
  rw [mul_pow,zeta_pow hn he] at hh'
  have h₁ : (2*M)^n ≤ K*|P.α n| := (div_le_iff₀ ha).mp (le_max_right _ _)
  have h₂ := (show K ≤ K^(n-1) by
    simpa using pow_le_pow_right₀ hK (show 1 ≤ n-1 by omega))
  have h₃ := (mul_le_mul_of_nonneg_right h₂ he.le).trans hh'
  rw [abs_div,← mul_div_assoc,div_le_one hH]
  apply le_of_pow_le_pow_left₀ (n := n) (by omega) hH.le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [mul_assoc,power_abs he ht,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₃ hH.le).trans_eq
    (by rw [← pow_succ,Nat.sub_add_cancel (by omega)])

end Contact
end ReturnLaws

