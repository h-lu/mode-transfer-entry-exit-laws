module

public import Statement
public import Proofs.NearPath
public import Proofs.Area

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Elementary weighted bounds on a subinterval -/

namespace Oscillation
open Complex
open scoped ComplexConjugate
variable {D : Oscillation} {u v M c ν x e s t : ℝ} {y : ℂ}
variable {f : ℝ → ℝ} {A : ℝ}

theorem Hyp.conv_le_mass (h : D.Hyp u v M c ν) (he : 0 < e) (i : Fin 2)
    (hs : s ∈ Icc (-u) v) (ht : t ∈ Icc (-u) v) (hst : s ≤ t)
    (cf : ContinuousOn f (Icc (-u) v)) (hf : ∀ x ∈ Icc s t, 0 ≤ f x) :
    D.convolution e i t s f ≤ ∫ x in s..t, f x := by
  apply intervalIntegral.integral_mono_on hst
    (cII ((discount_rev_cont (h.c_gap i) e ht).mul cf) hs ht) (cII cf hs ht)
  intro x hx
  exact mul_le_of_le_one_left (hf x hx)
    (discount_le_one he hx.2 (fun z _ => D.gap_nonneg i z))

theorem Hyp.conv_le_const (h : D.Hyp u v M c ν) (e : ℝ) (i : Fin 2)
    (hs : s ∈ Icc (-u) v) (ht : t ∈ Icc (-u) v) (hst : s ≤ t)
    (cf : ContinuousOn f (Icc (-u) v)) (hf : ∀ x ∈ Icc s t, f x ≤ A) :
    D.convolution e i t s f ≤ A * fromLeft (D.gap i) e s t := by
  have cd := discount_rev_cont (h.c_gap i) e ht
  rw [mul_comm,fromLeft,← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on hst
    (cII (cd.mul cf) hs ht) ((cII cd hs ht).mul_const _)
    (fun x hx => mul_le_mul_of_nonneg_left (hf x hx) (discount_pos _ _ _ _).le)

theorem Hyp.conv_split (h : D.Hyp u v M c ν) (he : 0 < e) (i : Fin 2)
    (hs : s ∈ Icc (-u) v) (hx : x ∈ Icc s t) (ht : t ∈ Icc (-u) v)
    (cf : ContinuousOn f (Icc (-u) v)) (hf : ∀ z ∈ Icc s t, 0 ≤ f z) :
    D.convolution e i t s f ≤ D.convolution e i x s f + ∫ z in x..t, f z := by
  have hx' := Icc_subset_Icc hs.1 ht.2 hx
  have cd := discount_rev_cont (h.c_gap i) e ht
  unfold convolution
  rw [← integral_cut (cd.fun_mul cf) hs hx' ht]
  apply add_le_add _ (h.conv_le_mass he i hx' ht hx.2 cf
    (fun z hz => hf z ⟨hx.1.trans hz.1,hz.2⟩))
  apply intervalIntegral.integral_mono_on hx.1 (cII (cd.mul cf) hs hx')
    (cII ((discount_rev_cont (h.c_gap i) e hx').mul cf) hs hx')
  intro z hz
  have hz' : z ∈ Icc s t := ⟨hz.1,hz.2.trans hx.2⟩
  refine mul_le_mul_of_nonneg_right ?_ (hf z hz')
  rw [← discount_chain (h.c_gap i) e ht hx' (Icc_subset_Icc hs.1 ht.2 hz')]
  exact mul_le_of_le_one_left (discount_pos _ _ _ _).le
    (discount_le_one he hx.2 (fun z _ => D.gap_nonneg i z))


theorem Hyp.kernel_bound (h : D.Hyp u v M c ν) (hm : 0 < M) (he : 0 < e)
    (i : Fin 2) (hs : s ∈ Icc (-u) v) (ht : t ∈ Icc (-u) v) (hst : s ≤ t) :
    ‖D.kernel e i t s‖ ≤ kernelK u v M :=
  (h.kernel_le hm e i ht hs).trans (mul_le_of_le_one_right (kernelK_pos _ _ _).le
    (discount_le_one he hst (fun z _ => D.gap_nonneg _ z)))

def variationK (u v M c : ℝ) := duhamelK u v M c * (2*waveK u v M + (v+u)*waveK u v M)

theorem variationK_pos (hu : 0 < u) (hv : 0 < v) (hm : 0 < M) (hc : 0 < c) :
    0 < variationK u v M c := by
  have := duhamelK_pos u v hm hc
  have := waveK_pos u v M
  unfold variationK
  positivity

theorem Hyp.increment (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (he : 0 < e) (y : ℂ) (i : Fin 2) (hs : s ∈ Icc (-u) v)
    (ht : t ∈ Icc (-u) v) (hst : s ≤ t) :
    ‖D.wave u e y i t - D.kernel e i t s * D.wave u e y i s‖ ≤
      e * duhamelK u v M c * (D.size u e y t + discount (D.gap i) e t s * D.size u e y s +
        D.convolution e i t s (D.size u e y)) +
      (kernelK u v M*M) *
        D.convolution e i t s (fun x => ‖D.wave u e y (other i) x‖) := by
  have h₁ := h.duhamel hm hc he y i hs ht hst
  have h₂ := h.feed_integral hm e i hs ht hst (h.c_wave he y (other i))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

theorem Hyp.increment_mass (h : D.Hyp u v M c ν) (hm : 0 < M) (hc : 0 < c)
    (he : 0 < e) (hy : ‖y‖ = 1) (i : Fin 2) (hs : s ∈ Icc (-u) v)
    (ht : t ∈ Icc (-u) v) (hst : s ≤ t) :
    ‖D.wave u e y i t - D.kernel e i t s * D.wave u e y i s‖ ≤
      e * variationK u v M c +
      (kernelK u v M*M) * ∫ x in s..t, ‖D.wave u e y (other i) x‖ := by
  apply (h.increment hm hc he y i hs ht hst).trans
  have hw := waveK_pos u v M
  have hd := duhamelK_pos u v hm hc
  rw [variationK,← mul_assoc e]
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    (h.conv_le_mass he _ hs ht hst (h.c_wave he y _).norm
      (fun _ _ => norm_nonneg _)) (mul_nonneg (kernelK_pos _ _ _).le hm.le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  apply add_le_add (add_le_add (h.size_le hm he hy ht) ?_)
  · apply (h.conv_le_mass he _ hs ht hst (h.c_size he y)
      (fun _ _ => D.size_pos _ _ _ _)).trans
    exact (integral_upper_const hst ((h.c_size he y).mono (Icc_subset_Icc hs.1 ht.2))
      (fun _ hz => h.size_le hm he hy (Icc_subset_Icc hs.1 ht.2 hz))).trans
      (mul_le_mul_of_nonneg_right (by linarith [hs.1,ht.2]) hw.le)
  · exact (mul_le_of_le_one_left (D.size_pos _ _ _ _)
      (discount_le_one he hst (fun z _ => D.gap_nonneg i z))).trans (h.size_le hm he hy hs)

end Oscillation
end ReturnLaws
