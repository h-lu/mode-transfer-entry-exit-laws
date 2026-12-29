module

public import Statement
public import Proofs.AbscissaBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A uniform forced estimate in fast time, including relative errors -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {A : Op n} {f g : ℝ → Vec n}
    {a b s t x y r d e C K H L M Q : ℝ}

def Frozen (A : Op n) (K : ℝ) :=
  ∀ a b, Control (fun _ => A) a b K

theorem Frozen.large (h : Frozen A K) : 1 ≤ K := (h 0 0).large

theorem Frozen.pos (h : Frozen A K) : 0 < K := one_pos.trans_le h.large

theorem Frozen.forced (h : Frozen A K) (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (A (f t) + g t) t)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ L) :
    ‖f b‖ ≤ K*‖f a‖ + gain K * L := by
  obtain ⟨e,he,hs⟩ := (h 0 0).ready.exists
  have hp := hs.1
  have hr : Ready (fun _ => A) (a*e) (b*e) e K := ⟨h _ _,hs⟩
  have hm (x : ℝ) (hx : x ∈ Icc (a*e) (b*e)) : x/e ∈ Icc a b :=
    ⟨(le_div_iff₀ hp).mpr hx.1,(div_le_iff₀ hp).mpr hx.2⟩
  have hv := hr.fixed (f := fun t => f (t/e)) (g := fun t => g (t/e)) hL
    (fun t ht => by
      simpa only [Function.comp_def] using
        (hf _ (hm t ht)).scomp t ((hasDerivAt_id' t).div_const e))
    (fun t ht => hg _ (hm t ht)) (right_mem_Icc.mpr (mul_le_mul_of_nonneg_right hab hp.le))
  rw [mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_right₀ _ hp.ne'] at hv
  exact hv.trans (add_le_add_left (mul_le_of_le_one_right (mul_nonneg h.pos.le (norm_nonneg _))
    (fade_le h.pos hp (by simpa using mul_le_mul_of_nonneg_right hab hp.le))) _)

theorem Frozen.relative (h : Frozen A K) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧
      ‖v - A (f t)‖ ≤ tolerance K * ‖f t‖ + L) (hL : 0 ≤ L) :
    ‖f b‖ ≤ response K ‖f a‖ L := by
  have hc : ContinuousOn (fun t => ‖f t‖) (Icc a b) :=
    ContinuousOn.norm fun t ht => (hf t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨b,right_mem_Icc.mpr hab⟩ hc
  let g := fun t => deriv f t - A (f t)
  have hk := h.pos
  have ht := tolerance_pos hk
  have hb : ‖f s‖ ≤ K*‖f a‖ + gain K*(tolerance K*‖f s‖ + L) := by
    apply h.forced (g := g) hs.1 (by positivity)
    · intro t hts
      obtain ⟨v,hv,_⟩ := hf _ (Icc_subset_Icc_right hs.2 hts)
      simpa only [g,hv.deriv,add_sub_cancel] using hv
    intro t hts
    have ht' := Icc_subset_Icc_right hs.2 hts
    obtain ⟨v,hv,hg⟩ := hf _ ht'
    simp only [g,hv.deriv]
    exact hg.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hm ht') ht.le) _)
  have h₁ : gain K * (tolerance K*‖f s‖ + L) = ‖f s‖/2 + gain K*L := by
    have := gain_pos hk
    unfold tolerance
    field_simp
  apply le_trans (show ‖f b‖ ≤ ‖f s‖ from hm (right_mem_Icc.mpr hab))
  unfold response
  linarith only [hb,h₁]

theorem Frozen.weighted (h : Frozen (A - d • 1) K) (hab : a ≤ b)
    (hr : d ≤ r) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (ha : ‖f a‖ ≤ H * Real.exp (r*a))
    (hf : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧
      ‖v - A (f t)‖ ≤ tolerance K * ‖f t‖ + L * Real.exp (r*t)) :
    ‖f b‖ ≤ response K H L * Real.exp (r*b) := by
  let u t := Real.exp (-d*t) • f t
  let B := Real.exp ((r-d)*b)
  have hp : 0 < B := Real.exp_pos _
  have hb (t : ℝ) (ht : t ≤ b) (M : ℝ) (hM : 0 ≤ M) :
      Real.exp (-d*t) * (M*Real.exp (r*t)) ≤ M*B := by
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    exact Real.exp_le_exp.mpr (by rw [show -d*t+r*t=(r-d)*t by ring]
                                  exact mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr))
  have h₁ : ‖u a‖ ≤ H*B := by
    simp only [u,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans (hb a hab H hH)
  have h₂ : ‖u b‖ ≤ response K ‖u a‖ (L*B) := by
    apply h.relative hab _ (by positivity)
    intro t ht
    obtain ⟨v,hv,hv'⟩ := hf _ ht
    have he := (((hasDerivAt_id' t).const_mul (-d)).exp.smul hv)
    refine ⟨_,he,?_⟩
    have eq : Real.exp (-d*t) • v + (Real.exp (-d*t)*(-d*1)) • f t -
        (A-d • 1) (u t) = Real.exp (-d*t) • (v - A (f t)) := by
      simp only [u,sub_apply,smul_apply,
        one_apply_eq_self,map_smul,mul_one,smul_sub,mul_smul,neg_smul,smul_neg]
      abel
    rw [eq]
    simp only [u,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le).trans
    rw [mul_add,mul_left_comm _ (tolerance K)]
    exact add_le_add_right (hb t ht.2 L hL) _
  have h₃ : ‖u b‖ ≤ response K H L * B := by
    refine h₂.trans ?_
    unfold response
    rw [mul_assoc,add_mul,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left h₁ h.pos.le) _)
      (by norm_num)
  simp only [u,B,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at h₃
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-d*b))
  rwa [mul_left_comm _ (response K H L),← Real.exp_add,show -d*b+r*b=(r-d)*b by ring]

theorem Frozen.free (h : Frozen (A - d • 1) K) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, ∃ v, HasDerivAt f v s ∧
      ‖v - A (f s)‖ ≤ tolerance K * ‖f s‖) :
    ‖f t‖ ≤ 2*K*‖f 0‖ * Real.exp (d*t) := by
  have h' := h.weighted (f := f) ht le_rfl (norm_nonneg (f 0)) (le_refl (0:ℝ))
    (by simp) (by simpa using hf)
  simpa only [response,mul_zero,add_zero,mul_assoc] using h'

end Lyapunov
end ReturnLaws
