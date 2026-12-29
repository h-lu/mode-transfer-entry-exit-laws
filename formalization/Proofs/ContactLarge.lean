module

public import Statement
public import Proofs.ContactCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The large-height law, uniformly along any allowed parameter set -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

theorem Observed.signed_touch (h : P.Observed n δ T e M)
    (ho : Odd n → ∃ t, P.Touch n δ T e t)
    (hs : Odd n ∨ (Even n ∧ 0 < P.H δ e)) (hs' : Even n → s < 0) :
    ∃ t, P.Touch n δ T e t ∧ (Even n → 0 ≤ t/s) := by
  rcases hs with h₁|⟨h₁,h₂⟩
  · obtain ⟨t,ht⟩ := ho h₁
    exact ⟨t,ht,fun he => (Nat.not_even_iff_odd.mpr h₁ he).elim⟩
  have he := h.logs.small
  obtain ⟨t,ht,ht'⟩ := h.first h.logs.center (by
    rw [P.f_level n δ he,h.logs.level_zero,sub_zero]
    exact (mul_pos he h₂).le)
  exact ⟨t,ht',fun _ => div_nonneg_of_nonpos ht (hs' h₁).le⟩

theorem Regular.large_law (h : P.Regular n) (hc : P.Controlled) (hδ : 0 < δ)
    (hT : 0 < T) (ht : P.Coordinate n T (P.X n)) :
    ∃ C > 0, ∀ E, P.Large n δ E → Small fun e => e ∈ E → P.LargeLaw n δ T e C := by
  obtain ⟨K,hK,hk⟩ := power_error n
  obtain ⟨M,hM,hg⟩ := h.observed hc hδ hT ht
  have hm := zero_lt_one.trans_le hM
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.order; omega)
  have ha := abs_pos.mpr h.leading
  have hsep : 0 < P.separation n M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(K*(2*M)^2+2*M^2)/(n:ℝ),by positivity,?_⟩
  intro E hE
  filter_upwards [hg,hE _ hsep,hE _ (mul_pos hm (P.layer_pos n M)),
    (h.flat hc hδ M).eventually_lt_const (mul_pos ha (pow_pos hT n))] with e ho hs h₁ hf
  intro he'
  have he := ho.logs.small
  have htest := h.endpoint_test ho hf
  have hH := abs_pos.mp ((mul_pos hsep (zeta_pos n he)).trans (hs he'))
  constructor
  · intro hv hneg
    have hh := h₁ he'
    rw [abs_of_neg hneg] at hh
    apply (htest.2 hv).2.2.1.mpr
    exact lt_of_lt_of_le (by linarith only [hh]) (h.threshold_lower ho.logs hv)
  intro hcond
  obtain ⟨s,hs₀,hroot,hs'⟩ := h.least_power he hH hcond
  have hsi := h.power_inside he hT
    ((le_add_of_nonneg_right (mul_pos he hm).le).trans_lt hf) hroot.1
  obtain ⟨t,h₀,hside⟩ := ho.signed_touch htest.1 hcond hs'
  exact ⟨s,hsi,hs₀,hH,hroot,t,h₀,ho.logs.correction hK hk hH hs₀
    (Ioo_subset_Icc_self hsi) hroot.1 ⟨h₀.1,h₀.2.1⟩ hside (h.power_ratio he (hs he') hroot.1)⟩

end Contact
end ReturnLaws

