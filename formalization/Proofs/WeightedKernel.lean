module

public import Statement
public import Proofs.WeightedStep

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Stability of all weighted propagators under a small generator error -/

set_option synthInstance.maxHeartbeats 180000
namespace Propagator
variable {n : ℕ} {A B : ℝ → Op n} {e a b c x y t s r C D K L M R H : ℝ}
  {g w : ℝ → ℝ}

namespace Comparison
variable (h : Comparison A B g w e a b C D H)
include h

theorem bound (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hsmall : C*D*H ≤ 1/2) :
    ‖normEvol A g e t s‖ ≤ 2*C*w t*w s := by
  let V := fun y => ‖normEvol A g e y s‖ / w y
  have hi : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn V (Icc s t) :=
    ((forward_cont h.target h.rate e hs).norm.div h.weight (fun u hu => (h.pos u hu).ne')).mono hi
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hc
  have hp := h.pos y (hi hy)
  have hk : 0 ≤ V y := div_nonneg (norm_nonneg _) hp.le
  have hv (r : ℝ) (hr : r ∈ Icc s t) : ‖normEvol A g e r s‖ ≤ V y * w r :=
    (div_le_iff₀ (h.pos r (hi hr))).mp (hm hr)
  have hy' : y ∈ Icc s b := ⟨hy.1,hy.2.trans ht.2⟩
  have ha := h.step hs hy' hk (fun r hr => hv r ⟨hr.1,hr.2.trans hy.2⟩)
  have he := (norm_le_norm_sub_add (normEvol A g e y s) (normEvol B g e y s)).trans
    (add_le_add ha (h.kernel _ hs _ hy'))
  have hu : V y ≤ 2*C*w s := by
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hk) hp.le
    have hh' : V y * w y = ‖normEvol A g e y s‖ := div_mul_cancel₀ _ hp.ne'
    linarith only [he,hh,hh']
  exact (hv t (right_mem_Icc.mpr ht.1)).trans ((mul_le_mul_of_nonneg_right hu
    (h.pos t (hi (right_mem_Icc.mpr ht.1))).le).trans_eq (by ring))

theorem difference (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hsmall : C*D*H ≤ 1/2) :
    ‖normEvol A g e t s - normEvol B g e t s‖ ≤ 2*C^2*H*D*w t*w s := by
  have hc := h.cap
  have hw := h.pos _ hs
  refine (h.step hs ht (by positivity : 0 ≤ 2*C*w s) ?_).trans_eq (by ring)
  intro r hr
  exact (h.bound hs ⟨hr.1,hr.2.trans ht.2⟩ hsmall).trans_eq (by ring)
end Comparison

end Propagator
end ReturnLaws
