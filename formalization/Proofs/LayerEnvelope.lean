module

public import Statement
public import Proofs.FrozenScalar
public import Proofs.PlaneHit
public import Proofs.EntryMetric

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Closing the coupled variational estimates with an integrable coefficient -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {n d : ℕ} {μ C D L M B t s r a : ℝ} {w : ℝ → Vec d} {v : ℝ → Vec n} {A : Op n}


def envelope (μ D t : ℝ) := Real.exp (D/μ * (1 - Real.exp (-μ*t)))

theorem envelope_deriv (hμ : 0 < μ) (D t : ℝ) :
    HasDerivAt (envelope μ D) (D*envelope μ D t*Real.exp (-μ*t)) t := by
  have hh := (((((hasDerivAt_id' t).const_mul (-μ)).exp).const_sub 1).const_mul (D/μ)).exp
  unfold envelope
  convert hh using 1
  field_simp

theorem envelope_mono (hμ : 0 < μ) (hD : 0 ≤ D) : Monotone (envelope μ D) := by
  intro s t h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))) _)
    (div_nonneg hD hμ.le))

theorem envelope_bound (hμ : 0 < μ) (hD : 0 ≤ D) (t : ℝ) :
    envelope μ D t ≤ Real.exp (D/μ) :=
  Real.exp_le_exp.mpr (mul_le_of_le_one_right (div_nonneg hD hμ.le)
    (sub_le_self _ (Real.exp_pos _).le))

theorem envelope_control (hμ : 0 < μ) (hC : 0 ≤ C) (h₀ : w 0 = 0)
    (h : ∀ t ≥ 0, ∃ v, HasDerivAt w v t ∧
      ∀ B ≥ 0, (∀ s ∈ Icc 0 t, ‖w s‖ ≤ B) → ‖v‖ ≤ C*(1+B)*Real.exp (-μ*t))
    (ht : 0 ≤ t) : ‖w t‖ ≤ Real.exp ((2*C+1)/μ) := by
  let D := 2*C+1
  let b := envelope μ D
  have hD : 0 < D := by unfold D; positivity
  have hp (s) : 0 < b s := Real.exp_pos _
  have hi : b 0 = 1 := by simp [b,envelope]
  have hm : Monotone b := envelope_mono hμ hD.le
  have hd (s) : HasDerivAt b (D*b s*Real.exp (-μ*s)) s := envelope_deriv hμ D s
  apply le_trans _ (envelope_bound hμ hD.le t)
  change ‖w t‖ ≤ b t
  by_contra! hn
  have hc : ContinuousOn (fun s => ‖w s‖ - b s) (Icc 0 t) :=
    fun s hs => (((h s hs.1).choose_spec.1.continuousAt.norm).sub (hd s).continuousAt).continuousWithinAt
  obtain ⟨x,hx,hx₁,hh⟩ := first_equality ht hc (δ := 0) (by simp [h₀,hi])
    (sub_nonneg.mpr hn.le)
  have he := sub_eq_zero.mp hx₁
  have hu (s) (hs : s ∈ Icc 0 x) : ‖w s‖ ≤ b s := by
    rcases hs.2.eq_or_lt with rfl|hh'
    · exact he.le
    exact (sub_neg.mp (hh s ⟨hs.1,hh'⟩)).le
  have hmx : IsMaxOn (fun s => ‖w s‖^2 - b s^2) (Icc 0 x) x := by
    intro s hs
    change ‖w s‖^2 - b s^2 ≤ ‖w x‖^2 - b x^2
    rw [he,sub_self]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (hu _ hs) _)
  obtain ⟨v,hv,hv'⟩ := h x hx.1.le
  have hl := Frozen.max_slope hmx hx.1 le_rfl
    (hv.norm_sq.sub ((hd x).pow 2)).hasDerivWithinAt
  have hv₀ := hv' _ (hp x).le fun s hs => (hu s hs).trans (hm hs.2)
  have ha : 1 ≤ b x := hi.symm.le.trans (hm hx.1.le)
  have hs : ‖v‖ < D*b x*Real.exp (-μ*x) :=
    hv₀.trans_lt (mul_lt_mul_of_pos_right
      (by unfold D; nlinarith [mul_le_mul_of_nonneg_left ha hC]) (Real.exp_pos _))
  have hq := real_inner_le_norm (w x) v
  rw [he] at hq
  have hl' := hq.trans_lt (mul_lt_mul_of_pos_left hs (hp x))
  norm_num at hl hl'
  linarith only [hl,hl']

end Layer
end ReturnLaws
