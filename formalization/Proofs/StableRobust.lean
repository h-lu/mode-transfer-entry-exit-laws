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


/-! ## Weighted estimate under a bounded perturbation of the fast operator -/

set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n : ℕ} {B A : ℝ → Op n} {f g : ℝ → Vec n} {W U : ℝ → ℝ}
    {a b s t x y r d e C K H L M : ℝ}

def tolerance (K : ℝ) := 1/(2*gain K)

theorem tolerance_pos (hK : 0 < K) : 0 < tolerance K := by
  have := gain_pos hK
  unfold tolerance
  positivity

/-- Positive scale whose exponential decay is slower than the Lyapunov comparison. -/
structure Guard (W : ℝ → ℝ) (a b e K : ℝ) : Prop where
  pos : ∀ x ∈ Icc a b, 0 < W x
  slow : Envelope a b e K 1 W

namespace Guard
variable (h : Guard W a b e K)
include h

theorem cont : ContinuousOn W (Icc a b) := by
  intro x hx
  obtain ⟨_,p,hp,_⟩ := h.slow x hx
  exact hp.continuousWithinAt

theorem sub (hsub : Icc s t ⊆ Icc a b) : Guard W s t e K := by
  refine ⟨fun _ hx => h.pos _ (hsub hx),?_⟩
  intro x hx
  obtain ⟨h₁,p,hp,h₂⟩ := h.slow _ (hsub hx)
  exact ⟨h₁,p,hp.mono hsub,h₂⟩

theorem add (h' : Guard U a b e K) : Guard (fun x => W x + U x) a b e K := by
  have hh (x) (hx : x ∈ Icc a b) := add_pos (h.pos x hx) (h'.pos x hx)
  refine ⟨hh,?_⟩
  intro x hx
  obtain ⟨_,p,hp,h₁⟩ := h.slow _ hx
  obtain ⟨_,q,hq,h₂⟩ := h'.slow _ hx
  refine ⟨(hh _ hx).le,_,hp.fun_add hq,?_⟩
  rw [mul_add,mul_add]
  exact add_le_add h₁ h₂

theorem envelope (hr : 0 ≤ r) : Envelope a b e K 1 (fun t => r * W t) := by
  intro x hx
  obtain ⟨h₀,p,hp,h₁⟩ := h.slow _ hx
  refine ⟨mul_nonneg hr h₀,_,hp.const_mul r,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ hr]

theorem decay_bound (he : 0 < e) (hk : 0 < K) (hx : x ∈ Icc a b) :
    W a * fade K e 1 a x ≤ W x := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hf := oriented_exp (g := fun t => -(W t)) (ξ := 2*decay K)
    (abs_one : |(1:ℝ)| = 1) he (a := a) (b := b) ?_ ha hx (by simpa using hx.1)
  · rwa [neg_mul,neg_le_neg_iff] at hf
  intro t ht
  obtain ⟨hu,p,hp,h₁⟩ := h.slow _ ht
  refine ⟨_,hp.neg,?_⟩
  linarith only [h₁,mul_nonneg (decay_pos hk).le hu]

end Guard


theorem tail_guard (K : ℝ) (he : 0 < e) (a b : ℝ) :
    Guard (tail K e a) a b e K := by
  refine ⟨fun _ _ => tail_pos _ _ _ _,?_⟩
  intro t _
  refine ⟨(tail_pos _ _ _ _).le,_,(tail_deriv _ _ _ t).hasDerivWithinAt,?_⟩
  rw [mul_one,← mul_assoc,mul_div_cancel₀ _ he.ne']

structure Driven (A B : ℝ → Op n) (f g : ℝ → Vec n) (a b e K : ℝ) : Prop where
  eqn : ∀ x ∈ Icc a b, HasDerivWithinAt f ((1/e) • (B x (f x) + g x)) (Icc a b) x
  near : ∀ x ∈ Icc a b, ‖B x - A x‖ ≤ tolerance K

theorem Driven.forced (h : Driven A B f g a b e K)
    (he : 0 < e) (hK : 0 < K) (hf : ∀ x ∈ Icc a b, ‖f x‖ ≤ M * W x)
    (hg : ∀ x ∈ Icc a b, ‖g x‖ ≤ L * W x) :
    Forced A a b e K 1 f (fun t => ((tolerance K*M + L)/e) * W t) := by
  intro x hx
  refine ⟨(1/e) • ((B x-A x) (f x) + g x),?_,?_⟩
  · apply (h.eqn _ hx).congr_deriv
    rw [← smul_add,sub_apply]
    abel_nf
  apply le_add_of_nonneg_of_le (mul_nonneg hK.le (norm_nonneg _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/e)]
  have h₁ := ((B x-A x).le_opNorm (f x)).trans
    (mul_le_mul (h.near _ hx) (hf _ hx) (norm_nonneg _) (tolerance_pos hK).le)
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ (hg _ hx)))
    (by positivity : 0 ≤ 1/e)).trans_eq (by ring)


def response (K H L : ℝ) := 2*(K*H + gain K*L)

theorem Ready.robust (h : Ready A a b e K) (hd : Driven A B f g a b e K)
    (hw : Guard W a b e K) (hH : 0 ≤ H) (hL : 0 ≤ L) (ha : ‖f a‖ ≤ H*W a)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ L*W t) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ response K H L * W x := by
  have hk := h.1.pos
  have he := h.2.1
  have h₀ := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hc : ContinuousOn f (Icc a b) := fun _ hy => (hd.eqn _ hy).continuousWithinAt
  have hr : ContinuousOn (fun y => ‖f y‖ / W y) (Icc a b) :=
    hc.norm.div hw.cont (fun _ hy => (hw.pos _ hy).ne')
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a,h₀⟩ hr
  let M := ‖f s‖ / W s
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (hw.pos _ hs).le
  have hf (t) (ht : t ∈ Icc a b) : ‖f t‖ ≤ M*W t := (div_le_iff₀ (hw.pos _ ht)).mp (hm ht)
  have ht := tolerance_pos hk
  have hest := h.estimate (abs_one : |(1:ℝ)| = 1) (hd.forced he hk hf hg)
    (hw.envelope (by positivity)) h₀ hs (by simpa using hs.1)
  have h₁ : K*‖f a‖*fade K e 1 a s ≤ K*H*W s := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hk.le)
      (fade_pos _ _ _ _ _).le).trans ?_
    rw [← mul_assoc, mul_assoc (K*H)]
    exact mul_le_mul_of_nonneg_left (hw.decay_bound he hk hs) (by positivity)
  have h₂ : gain K*e*((tolerance K*M+L)/e*W s) = (M/2+gain K*L)*W s := by
    have := gain_pos hk
    unfold tolerance
    field_simp
  have h₃ : M ≤ K*H + (M/2+gain K*L) := by
    rw [h₂] at hest
    apply (div_le_iff₀ (hw.pos _ hs)).mpr
    rw [add_mul]
    exact hest.trans (add_le_add h₁ le_rfl)
  exact (hf _ hx).trans (mul_le_mul_of_nonneg_right (by unfold response; linarith only [h₃])
    (hw.pos _ hx).le)


theorem Ready.fixed (h : Ready A a b e K) (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f ((1/e) • (A t (f t) + g t)) t)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ L) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ K*‖f a‖*fade K e 1 a x + gain K*L := by
  have hk := h.1.pos
  have he := h.2.1
  have hfor : Forced A a b e K 1 f (fun _ => L/e) := by
    intro t ht
    refine ⟨(1/e) • g t,?_,?_⟩
    · rw [← smul_add]
      exact (hf _ ht).hasDerivWithinAt
    apply le_add_of_nonneg_of_le (mul_nonneg hk.le (norm_nonneg _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/e),
      one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hg _ ht) he.le
  have h₁ := h.estimate abs_one hfor (Envelope.const hk (div_nonneg hL he.le))
    (left_mem_Icc.mpr (hx.1.trans hx.2)) hx (by simpa using hx.1)
  apply h₁.trans_eq
  field_simp

theorem response_pos (hk : 0 < K) (hH : 0 ≤ H) (hL : 0 < L) :
    0 < response K H L := by
  have := gain_pos hk
  unfold response
  positivity

end Lyapunov
end ReturnLaws
