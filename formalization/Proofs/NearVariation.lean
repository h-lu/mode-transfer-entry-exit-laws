module

public import Statement
public import Proofs.NearKernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Derivative comparisons and removal of the conjugate phase -/

theorem norm_increment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ} {f : ℝ → E} {r : ℝ → ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (cr : ContinuousOn r (Icc a b))
    (hd : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ ‖p‖ ≤ r x) :
    ‖f t - f s‖ ≤ ∫ x in s..t, r x := by
  by_cases h₀ : ‖f t - f s‖ = 0
  · rw [h₀]
    apply intervalIntegral.integral_nonneg hst
    intro x hx
    obtain ⟨p,_,hp⟩ := hd x (Icc_subset_Icc hs.1 ht.2 hx)
    exact (norm_nonneg _).trans hp
  obtain ⟨L,hL,hL'⟩ := exists_dual_vector ℝ (f t - f s) h₀
  have h : AntitoneOn (fun x => L (f x) - ∫ u in s..x, r u) (Icc a b) := by
    apply anti_of_slope
    intro x hx
    obtain ⟨p,hp,hp'⟩ := hd x hx
    refine ⟨_,(L.hasFDerivAt.comp_hasDerivWithinAt x hp).fun_sub
      (Volterra.primitive cr hs hx),sub_nonpos.mpr ?_⟩
    have hl := L.le_opNorm p
    rw [hL,one_mul,Real.norm_eq_abs] at hl
    exact (le_abs_self _).trans (hl.trans hp')
  have hc := h hs ht hst
  simp only [intervalIntegral.integral_same,sub_zero] at hc
  change L (f t - f s) = ‖f t - f s‖ at hL'
  rw [← hL',map_sub]
  linarith

theorem norm_residual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b s t : ℝ} {f F : ℝ → E} {r : ℝ → ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (cF : ContinuousOn F (Icc a b))
    (cr : ContinuousOn r (Icc a b))
    (hd : ∀ x ∈ Icc a b, ∃ p, HasDerivWithinAt f p (Icc a b) x ∧ ‖p-F x‖ ≤ r x) :
    ‖f t - f s - ∫ x in s..t, F x‖ ≤ ∫ x in s..t, r x := by
  have h := norm_increment (f := fun x => f x - ∫ y in s..x, F y) hs ht hst cr
    (fun x hx => by
      obtain ⟨p,hp,hp'⟩ := hd x hx
      exact ⟨_,hp.fun_sub (Volterra.primitive cF hs hx),hp'⟩)
  rwa [intervalIntegral.integral_same,sub_zero,sub_right_comm] at h

namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}

def mismatch (D : Oscillation) (i j : Fin 2) (x : ℝ) := conj (D.μ j x) - D.μ i x

def quotient (D : Oscillation) (i j : Fin 2) (x : ℝ) := D.c i j x / D.mismatch i j x

def quotientK (M c : ℝ) := M/c + (M*(2*M)+M*(2*M))/c^2

theorem Hyp.mismatch_le (h : D.Hyp u v M c ν) (hc : 0 < c)
    (i j : Fin 2) (hx : x ∈ Icc (-u) v) : c ≤ ‖D.mismatch i j x‖ := by
  have hp := neg_le_abs (D.mismatch i j x).im
  apply le_trans _ (hp.trans (abs_im_le_norm _))
  rw [mismatch,sub_im,conj_im]
  linarith [(h.1 i).2.1 _ hx,(h.1 j).2.1 _ hx]

theorem Hyp.quotient_le (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (i j : Fin 2) (hx : x ∈ Icc (-u) v) : ‖D.quotient i j x‖ ≤ quotientK M c := by
  rw [quotient,norm_div]
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact div_le_div₀ hm.le ((h.cross i j).bound hx) hc (h.mismatch_le hc i j hx)

theorem Hyp.quotient_deriv (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (i j : Fin 2) (hx : x ∈ Icc (-u) v) :
    ∃ p, HasDerivWithinAt (D.quotient i j) p (Icc (-u) v) x ∧ ‖p‖ ≤ quotientK M c := by
  have hl := h.mismatch_le hc i j hx
  have hd : HasDerivWithinAt (D.mismatch i j)
      (conj (derivWithin (D.μ j) (Icc (-u) v) x) - derivWithin (D.μ i) (Icc (-u) v) x)
      (Icc (-u) v) x :=
    (complex_conj_deriv ((h.mu j).d1 hx)).fun_sub ((h.mu i).d1 hx)
  refine ⟨_,((h.cross i j).d1 hx).div hd (norm_pos_iff.mp (hc.trans_le hl)),?_⟩
  rw [norm_div,norm_pow]
  apply le_add_of_nonneg_of_le (by positivity)
  apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hc.le hl 2)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply add_le_add (mul_le_mul ((h.cross i j).d1_le hx) _ (norm_nonneg _) hm.le)
    (mul_le_mul ((h.cross i j).bound hx) _ (norm_nonneg _) hm.le)
  · rw [mismatch,two_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_conj]
    exact add_le_add ((h.mu j).bound hx) ((h.mu i).bound hx)
  · rw [two_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_conj]
    exact add_le_add ((h.mu j).d1_le hx) ((h.mu i).d1_le hx)


def errK (M c : ℝ) := quotientK M c + M*quotientK M c + quotientK M c * (2*M)

theorem quotientK_pos (hm : 0 < M) (hc : 0 < c) : 0 < quotientK M c := by
  unfold quotientK; positivity

theorem errK_pos (hm : 0 < M) (hc : 0 < c) : 0 < errK M c := by
  have := quotientK_pos hm hc
  unfold errK; positivity

def shift (D : Oscillation) (u e : ℝ) (y : ℂ) (i j : Fin 2) (x : ℝ) :=
  e * D.quotient i j x * conj (D.wave u e y j x)

theorem Hyp.shift_deriv (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (he : 0 < e) (y : ℂ) (i j : Fin 2) (hx : x ∈ Icc (-u) v) :
    ∃ p, HasDerivWithinAt (D.shift u e y i j)
      (D.diagonal e i x * D.shift u e y i j x + D.c i j x * conj (D.wave u e y j x)
        + e * p) (Icc (-u) v) x ∧ ‖p‖ ≤ errK M c * D.size u e y x := by
  obtain ⟨p,hp,hp'⟩ := h.quotient_deriv hm hc i j hx
  let Q := D.quotient i j x
  let W := D.wave u e y j x
  let B := D.b i i x
  let F := D.interaction u e y j x
  refine ⟨(p-B*Q)*conj W + Q*conj F,?_,?_⟩
  · have hn : D.mismatch i j x ≠ 0 := norm_pos_iff.mp (hc.trans_le (h.mismatch_le hc i j hx))
    have ha : (e:ℂ) * (conj (D.orderZero e j x) - D.orderZero e i x) = D.mismatch i j x := by
      have hne := ofReal_ne_zero.mpr he.ne'
      simp only [orderZero,map_div₀,map_sub,conj_ofReal,mismatch]
      field_simp
      ring
    have hb : (e:ℂ) * (conj (D.orderZero e j x) - D.orderZero e i x) * Q = D.c i j x := by
      unfold Q
      rw [ha,quotient,mul_div_cancel₀ _ hn]
    convert (hp.const_mul (e:ℂ)).fun_mul (complex_conj_deriv (h.ode he y j hx)) using 1
    · rfl
    · rw [map_add,map_mul,diagonal,shift]
      change _ * ((e:ℂ) * Q * conj W) + D.c i j x * conj W + _ = _
      rw [← hb]
      unfold B F W Q
      ring
  · apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_conj,norm_conj,errK,add_mul]
    have hq : ‖Q‖ ≤ quotientK M c := h.quotient_le hm hc i j hx
    apply add_le_add
    · refine mul_le_mul ?_ (D.wave_size _ _ _ j _) (norm_nonneg _) ?_
      · apply (norm_sub_le _ _).trans
        rw [norm_mul]
        exact add_le_add hp' (mul_le_mul ((h.direct i i).bound hx) hq (norm_nonneg _) hm.le)
      · have := quotientK_pos hm hc
        positivity
    · rw [mul_assoc]
      exact mul_le_mul hq (h.interaction_le _ _ j hx) (norm_nonneg _) (quotientK_pos hm hc).le

end Oscillation
end ReturnLaws

