module

public import Statement
public import Proofs.StableWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Accumulation of the transverse term in the scalar equation -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B : ℝ → Op n} {p : ℝ → ℝ} {q : ℝ → Vec n}
variable {a b s t x y r d e C K A Q L M : ℝ}

def slope (K : ℝ) := K + K^2 + K^2*gain K

theorem slope_pos (hk : 0 < K) : 0 < slope K := by unfold slope gain; positivity

def cost (a b K : ℝ) := slope K * (b-a + 1/decay K)

theorem cost_pos (hab : a ≤ b) (hk : 0 < K) : 0 < cost a b K :=
  mul_pos (slope_pos hk) (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hab)
    (one_div_pos.mpr (decay_pos hk)))

theorem scalar_difference (hk : 0 < K) (he : 0 < e) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hL : 0 ≤ L)
    (hp : ∀ x ∈ Icc a b, ∃ r, HasDerivWithinAt p r (Icc a b) x ∧
      |r| ≤ L*(e*A + Q*tail K e a x))
    (ht : t ∈ Icc a b) :
    |p t-p b| ≤ L * (b-a + 1/decay K) * e * weight K e a A Q t := by
  let V := fun x => L*e*((b-x)*A + (1/decay K)*Q*tail K e a x)
  have hd (x) : HasDerivAt V (-(L*(e*A + Q*tail K e a x))) x := by
    have hr := decay_pos hk
    convert (((((hasDerivAt_id' x).const_sub b).mul_const A).fun_add
      ((tail_deriv K e a x).const_mul (1/decay K*Q))).const_mul (L*e)) using 1
    field_simp
    ring
  have hg : MonotoneOn (fun x => p x - V x) (Icc a b) := by
    apply mono_of_slope
    intro x hx
    obtain ⟨r,hr,hb⟩ := hp x hx
    exact ⟨_,hr.fun_sub (hd x).hasDerivWithinAt,sub_nonneg.mpr (abs_le.mp hb).1⟩
  have hh : AntitoneOn (fun x => p x + V x) (Icc a b) := by
    apply anti_of_slope
    intro x hx
    obtain ⟨r,hr,hb⟩ := hp x hx
    exact ⟨_,hr.fun_add (hd x).hasDerivWithinAt,by linarith only [(abs_le.mp hb).2]⟩
  have h₀ := hg ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  have h₁ := hh ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  have hr := decay_pos hk
  have hb : 0 ≤ V b := by unfold V tail; rw [sub_self]; positivity
  have hh' : |p t-p b| ≤ V t := by
    dsimp only at h₀ h₁
    rw [abs_le]; constructor <;> linarith only [h₀,h₁,hb]
  apply hh'.trans
  have hx : 0 ≤ b-a := sub_nonneg.mpr (ht.1.trans ht.2)
  have ha : 0 ≤ t-a := sub_nonneg.mpr ht.1
  have hz := tail_pos K e a t
  unfold V weight
  linarith only [show 0 ≤ L*e*((t-a)*A+(1/decay K)*A+(b-a)*(Q*tail K e a t)) by positivity]

theorem aggregate (hk : 0 < K) (hp : 0 ≤ A) (hq : 0 ≤ Q)
    (he : 0 < e) (he' : e ≤ 1) (hm : 0 ≤ M) :
    K*(e*(M*(A+Q)) + (K*Q+gain K*e*(K*M*(A+Q)))) ≤
      slope K*(1+M)*(e*A+Q) := by
  have hg := gain_pos hk
  have h₀ : e*(A+Q) ≤ e*A+Q := by
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hq he')
  have h₁ : Q ≤ e*A+Q := le_add_of_nonneg_left (by positivity)
  have h₂ : M*(e*(A+Q)) ≤ (1+M)*(e*A+Q) :=
    mul_le_mul (le_add_of_nonneg_left zero_le_one) h₀ (by positivity) (by positivity)
  have h₃ := h₁.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hm))
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left h₂ hk.le,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K^2*gain K by positivity),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg K)]


namespace Channel
variable (h : Channel B p q a b e K d)
include h

theorem slow_bound (he : e ≤ 1) (hA : 0 ≤ A) (hs : Source q a b d Q)
    (hM : 0 ≤ M) (hp : ∀ t ∈ Icc a b, |p t| ≤ M * weight K e a A Q t)
    (ht : t ∈ Icc a b) :
    |p t-p b| ≤ cost a b K * (1+M) * e * weight K e a A Q t := by
  have hl := slope_pos h.pos
  rw [cost,mul_right_comm (slope K)]
  apply scalar_difference h.pos h.small hA hs.1 (by positivity) _ ht
  intro x hx
  obtain ⟨r,hr,hb⟩ := h.slow _ hx
  refine ⟨r,hr,hb.trans ?_⟩
  have hf := h.fast_bound hA hs hM hp hx
  rw [mul_assoc K Q] at hf
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hp _ hx) h.small.le) hf) h.pos.le).trans
      (aggregate h.pos hA (mul_nonneg hs.1 (tail_pos _ _ _ _).le) h.small he hM)

theorem majorize (he : e ≤ 1) (hl : cost a b K*e ≤ 1/2)
    (hA : 0 < A) (hb : |p b| ≤ A) (hs : Source q a b d Q) :
    ∀ t ∈ Icc a b, |p t| ≤ 3 * weight K e a A Q t := by
  let W := weight K e a A Q
  have hw (t) : 0 < W t := weight_pos hA hs.1 _ _ _ _
  have hc : ContinuousOn p (Icc a b) :=
    fun _ hx => (h.slow _ hx).choose_spec.1.continuousWithinAt
  have hh : ContinuousOn (fun x => |p x|/W x) (Icc a b) :=
    hc.abs.div (fun x _ => (weight_deriv _ _ _ _ _ x).continuousAt.continuousWithinAt)
      (fun _ _ => (hw _).ne')
  obtain ⟨s,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.span) hh
  let M := |p s|/W s
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (hw s).le
  have hp (x) (hx : x ∈ Icc a b) : |p x| ≤ M*W x := (div_le_iff₀ (hw x)).mp (hm hx)
  have h₁ := h.slow_bound he hA.le hs hM hp ht
  have h₂ : |p b| ≤ W s :=
    hb.trans (le_add_of_nonneg_right (mul_nonneg hs.1 (tail_pos _ _ _ _).le))
  have h₃ : M ≤ 1 + cost a b K*e*(1+M) := by
    apply (div_le_iff₀ (hw s)).mpr
    have hh' := norm_le_norm_add_norm_sub' (p s) (p b)
    simp only [Real.norm_eq_abs] at hh'
    unfold W at *
    linarith only [hh',h₂,h₁]
  have h₄ : M ≤ 3 := by
    linarith only [h₃,mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+M by positivity)]
  exact fun x hx => (hp _ hx).trans (mul_le_mul_of_nonneg_right h₄ (hw x).le)

end Channel
end Lyapunov
end ReturnLaws
