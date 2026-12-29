module

public import Statement
public import Proofs.OutgoingOrbit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniqueness and improper variation of constants with faster than spectral decay -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
open Lyapunov Perron Asymptotics
variable {n : ℕ} {A : Op n} {f g : ℝ → Vec n} {x t s a b K r l d C M : ℝ}

theorem decay (hd : d < r) (s C : ℝ) :
    Tendsto (fun t : ℝ => C * Real.exp (d*(s-t)) * Real.exp (r*t)) atBot (𝓝 0) := by
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot (sub_pos.mpr hd))).const_mul (C*Real.exp (d*s))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with t
  change C*Real.exp _ * Real.exp _ = _
  rw [mul_assoc,← Real.exp_add,mul_assoc C (Real.exp (d*(s-t))),← Real.exp_add]
  congr 2
  change d*s+(r-d)*t = _
  ring

theorem past_zero (hf : Frozen (A - d • 1) K) (hd : d < r)
    (h : f =O[atBot] (fun s => Real.exp (r*s)))
    (he : ∀ t ≤ s, ∃ v, HasDerivAt f v t ∧ ‖v - A (f t)‖ ≤ tolerance K * ‖f t‖) :
    f s = 0 := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  have hz := decay hd s (2*K*C)
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hz ?_) (norm_nonneg _)
  filter_upwards [hb.bound,eventually_le_atBot s] with a ha hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ha
  have hh := hf.free (f := fun t => f (t+a)) (sub_nonneg.mpr hs) (by
    intro t ht
    obtain ⟨v,hv,hl⟩ := he (t+a) (le_sub_iff_add_le.mp ht.2)
    exact ⟨v,hv.comp_add_const t a,hl⟩)
  rw [sub_add_cancel,zero_add] at hh
  have hk := hf.pos
  exact hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity)) (Real.exp_pos _).le).trans_eq (by ring))

theorem semi_bound (hf : Frozen (A - d • 1) K) (ht : 0 ≤ t) (v : Vec n) :
    ‖semi A t v‖ ≤ 2*K * ‖v‖ * Real.exp (d*t) := by
  have hh := hf.free (f := fun s => semi A s v) ht (by
    intro s _
    have hv := (semi_deriv A s).clm_apply (hasDerivAt_const s v)
    refine ⟨_,hv,?_⟩
    have := tolerance_pos hf.pos
    simp only [mul_apply_eq_comp,map_zero,add_zero,sub_self,norm_zero]
    positivity)
  simpa only [semi_zero,one_apply_eq_self] using hh

theorem kernel_bound (hf : Frozen (A - d • 1) K) (ht : t ≤ s) (hg : ‖g t‖ ≤ C*Real.exp (r*t)) :
    ‖semi A (s-t) (g t)‖ ≤ 2*K*C * Real.exp (d*(s-t)) * Real.exp (r*t) := by
  have hk := hf.pos
  exact (semi_bound hf (sub_nonneg.mpr ht) (g t)).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity)) (Real.exp_pos _).le).trans_eq (by ring))

theorem improper (hf : Frozen (A - d • 1) K) (hd : d < r)
    (h : f =O[atBot] (fun t => Real.exp (r*t)))
    (he : ∀ t ≤ s, HasDerivAt f (A (f t) + g t) t)
    (hc : ContinuousOn g (Iic s)) (hg : ∀ t ≤ s, ‖g t‖ ≤ C*Real.exp (r*t)) :
    IntegrableOn (fun t => semi A (s-t) (g t)) (Iic s) ∧
      (∫ t in Iic s, semi A (s-t) (g t)) = f s := by
  have hi : IntegrableOn (fun t => semi A (s-t) (g t)) (Iic s) := by
    have ht : Continuous (fun t => semi A (s-t)) :=
      (semi_cont A).comp (continuous_const.sub continuous_id')
    apply ((integrableOn_exp_mul_Iic (sub_pos.mpr hd) s).const_mul
      (2*K*C*Real.exp (d*s))).mono'
      ((ht.continuousOn.clm_apply hc).aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    apply (kernel_bound hf ht (hg t ht)).trans_eq
    rw [mul_assoc,← Real.exp_add,mul_assoc (2*K*C) (Real.exp (d*s)),← Real.exp_add]
    congr 2
    ring
  have ht : Tendsto (fun t => semi A (s-t) (f t)) atBot (𝓝 0) := by
    obtain ⟨M,hm⟩ := h.bound
    apply squeeze_zero_norm' _ (decay hd s (2*K*M))
    filter_upwards [hm,eventually_le_atBot s] with t ht hts
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ht
    exact kernel_bound hf hts ht
  have hh (t) (hu : t ∈ Iic s) : HasDerivAt (fun u => semi A (s-u) (f u))
      (semi A (s-t) (g t)) t := by
    have hl : HasDerivAt (semi A) (semi A (s-t)*A) (s-t) := hasDerivAt_exp_smul_const A (s-t)
    have hm := (hl.scomp t ((hasDerivAt_id' t).const_sub s)).clm_apply (he t hu)
    apply hm.congr_deriv
    simp only [Function.comp_def,map_add,neg_one_smul,neg_apply,mul_apply_eq_comp]
    abel
  have hm := integral_Iic_of_hasDerivAt_of_tendsto' hh hi ht
  rw [sub_self,semi_zero,one_apply_eq_self,sub_zero] at hm
  exact ⟨hi,hm⟩

theorem metric (A : Op n) (hd : absc A < d) : ∃ K, Frozen (A - d • 1) K := by
  have hh : Below (A - d • 1) 0 := by
    intro z hz
    have ht := re_le_absc ((spectral_shift _ _ _).mp hz)
    rw [Complex.add_re,Complex.ofReal_re] at ht
    linarith
  obtain ⟨K,_,hk⟩ := compact_frozen (B := fun _ : ℝ => A - d • 1)
    (isCompact_singleton (x := (0:ℝ))) continuousOn_const (fun _ _ => hh)
  exact ⟨K,hk 0 rfl⟩

end Outgoing
end ReturnLaws
