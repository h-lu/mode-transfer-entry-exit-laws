module

public import Statement
public import Proofs.Moments

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Bounded derivatives for the direct and conjugate coefficients -/

open Complex
open scoped ComplexConjugate
variable {a b u v M c ν t : ℝ} {f g : ℝ → ℂ} {j m : ℕ}

theorem complex_conj_deriv {S : Set ℝ} {z : ℂ} (h : HasDerivWithinAt f z S t) :
    HasDerivWithinAt (fun x => conj (f x)) (conj z) S t :=
  (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt t h

namespace CBound

theorem bound (hf : CBound m a b M f) (ht : t ∈ Icc a b) : ‖f t‖ ≤ M := by
  simpa only [iteratedDerivWithin_zero] using hf.2 0 (Nat.zero_le _) t ht

theorem complex_sub (hf : CBound m a b M f) (hg : CBound m a b M g) (hab : a < b) :
    CBound m a b (2*M) (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  intro r hr x hx
  have hle : (r : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hr
  change ‖iteratedDerivWithin r (f-g) (Icc a b) x‖ ≤ _
  rw [iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hab)
    ((hf.1.of_le hle) x hx) ((hg.1.of_le hle) x hx)]
  exact (norm_sub_le _ _).trans (by linarith [hf.2 r hr x hx,hg.2 r hr x hx])

theorem dj (hf : CBound m a b M f) (hab : a < b) (hj : j < m)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j+1) f (Icc a b) t) (Icc a b) t := by
  rw [iteratedDerivWithin_succ]
  exact (hf.1.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj)
    (uniqueDiffOn_Icc hab) _ ht).hasDerivWithinAt

theorem d1 (hf : CBound 4 a b M f) (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (derivWithin f (Icc a b) t) (Icc a b) t :=
  (hf.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt

theorem c1 (hf : CBound 4 a b M f) (hab : a < b) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
  hf.1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)

theorem d1_le (hf : CBound 4 a b M f) (ht : t ∈ Icc a b) :
    ‖derivWithin f (Icc a b) t‖ ≤ M := by
  simpa only [iteratedDerivWithin_one] using hf.2 1 (by decide) _ ht

theorem at_zero (hf : CBound m a b M f) (ha : a < 0) (hb : 0 < b) (hj : j ≤ m) :
    iteratedDerivWithin j f (Icc a b) 0 = iteratedDeriv j f 0 :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (ha.trans hb))
    ((hf.1.contDiffAt (Icc_mem_nhds ha hb)).of_le (by exact_mod_cast hj)) ⟨ha.le,hb.le⟩

end CBound


namespace Oscillation
variable {D : Oscillation}

theorem band (hu : 0 < u) (hv : 0 < v) : -u < v := (neg_neg_of_pos hu).trans hv

theorem center (hu : 0 < u) (hv : 0 < v) : (0:ℝ) ∈ Icc (-u) v :=
  ⟨(neg_neg_of_pos hu).le,hv.le⟩

theorem Hyp.mu (h : D.Hyp u v M c ν) (i : Fin 2) :
    CBound 4 (-u) v M (D.μ i) := (h.1 i).1

theorem Hyp.direct (h : D.Hyp u v M c ν) (i j : Fin 2) :
    CBound 4 (-u) v M (D.b i j) := ((h.1 i).2.2 j).1

theorem Hyp.cross (h : D.Hyp u v M c ν) (i j : Fin 2) :
    CBound 4 (-u) v M (D.c i j) := ((h.1 i).2.2 j).2

theorem Hyp.gap (h : D.Hyp u v M c ν) (hab : -u < v) :
    CBound 4 (-u) v (2*M) D.g :=
  (h.mu 1).complex_sub (h.mu 0) hab

theorem Hyp.re_right (h : D.Hyp u v M c ν) (ht : t ∈ Icc (-u) v) (hp : 0 ≤ t) :
    c*t ≤ (D.g t).re := by
  rcases hp.eq_or_lt with he|hp
  · rw [← he,h.2.1]; simp
  · apply le_of_mul_le_mul_left _ hp
    linarith [h.2.2 t ht]

theorem Hyp.re_left (h : D.Hyp u v M c ν) (ht : t ∈ Icc (-u) v) (hp : t ≤ 0) :
    (D.g t).re ≤ c*t := by
  rcases hp.eq_or_lt with he|hp
  · rw [he,h.2.1]; simp
  · apply le_of_mul_le_mul_left _ (neg_pos.mpr hp)
    linarith [h.2.2 t ht]

theorem Hyp.g_deriv (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v) :
    c ≤ (deriv D.g 0).re ∧ ‖deriv D.g 0‖ ≤ 2*M ∧ ‖iteratedDeriv 2 D.g 0‖ ≤ 2*M := by
  have hg := h.gap (band hu hv)
  have h₀ : (0:ℝ) ∈ Icc (-u) v := center hu hv
  have he := hg.d1 h₀
  have had := he.hasDerivAt (Icc_mem_nhds (neg_neg_of_pos hu) hv)
  have hh : HasDerivAt (fun t => (D.g t).re) (deriv D.g 0).re 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt 0 had.differentiableAt.hasDerivAt
  refine ⟨?_,had.deriv.symm ▸ hg.d1_le h₀,?_⟩
  · apply ge_of_tendsto hh.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (neg_neg_of_pos hu) hv)] with t ht ht'
    have hp : 0 < t := ht
    simp only [zero_add,h.2.1,neg_mul,neg_re,mul_re,I_re,I_im,ofReal_im,
      zero_mul,mul_zero,sub_zero,neg_zero,smul_eq_mul]
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hp).mpr (h.re_right ht' hp.le)
  · rw [← hg.at_zero (neg_neg_of_pos hu) hv (by decide : 2 ≤ 4)]
    exact hg.2 _ (by decide) _ h₀

end Oscillation
end ReturnLaws

