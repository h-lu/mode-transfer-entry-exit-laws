module

public import Statement
public import Proofs.GradeJets
public import Proofs.CompactLipschitz

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Remainder bound for the one-sided coefficients in the statement -/

open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℕ} {C e r : ℝ}

theorem trunc_remainder {f : ℝ → F} (he : 0 < e) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 e, ContDiffAt ℝ ∞ f t)
    (hb : ∀ t ∈ Icc 0 e, ‖iteratedDeriv (J+1) f t‖ ≤ C) :
    ‖f e - trunc J (fun i => coeff i f) e‖ ≤ C*e^(J+1) := by
  have hd := uniqueDiffOn_Icc he
  have ht : ContDiffOn ℝ (J+1:ℕ∞ω) f (Icc 0 e) :=
    fun t ht => ((h t ht).of_le (by simp)).contDiffWithinAt
  have hs (t) (hu : t ∈ Icc 0 e) : ‖iteratedDerivWithin (J+1) f (Icc 0 e) t‖ ≤ C := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hd ((h _ hu).of_le (by simp)) hu]; exact hb _ hu
  have hh := taylor_mean_remainder_bound ht (right_mem_Icc.mpr he.le) hs
  have hu := left_mem_Icc.mpr he.le
  have heq : taylorWithinEval f J (Icc 0 e) 0 e = trunc J (fun i => coeff i f) e := by
    rw [taylor_within_apply,trunc]
    apply Finset.sum_congr rfl
    intro i _
    have hh := (h 0 hu).of_le (by simp : (i:ℕ∞ω) ≤ ∞)
    rw [coeff,iteratedDerivWithin_eq_iteratedDeriv hd hh hu,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) hh self_mem_Ici,
      sub_zero,smul_smul,mul_comm]
  rw [heq,sub_zero] at hh
  exact hh.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos J))


theorem uniform_taylor {K : Set E} (hk : IsCompact K) {H : E → ℝ → F}
    (h : ∀ u ∈ K, ∀ᶠ z in 𝓝 (u,(0:ℝ)), ContDiffAt ℝ ∞ (Function.uncurry H) z) (J : ℕ) :
    ∀ᶠ C : ℝ in atTop, Small fun r => ∀ u ∈ K, ∀ p ∈ ball u r, ∀ e ∈ Ioo 0 r,
      ‖H p e - trunc J (fun i => coeff i (H p)) e‖ ≤ C*e^(J+1) := by
  let P := fun C (z : E × ℝ) =>
    ContDiffAt ℝ ∞ (Function.uncurry H) z ∧ ‖iteratedDeriv (J+1) (H z.1) z.2‖ ≤ C
  have hh : ∀ᶠ C : ℝ in atTop, Small fun r => ∀ z ∈ K ×ˢ {(0:ℝ)}, ∀ y ∈ ball z r,
      ∀ _ ∈ ball z r, P C y := by
    refine compact_balls (P := fun C y _ => P C y) (hk.prod isCompact_singleton) ?_
    rintro ⟨u,t⟩ ⟨hu,(rfl : t = 0)⟩
    have hd := h u hu
    let L := fun z : E × ℝ => iteratedDeriv (J+1) (H z.1) z.2
    have hc : ContDiffAt ℝ ∞ L (u,0) :=
      partial_iterated (f := fun z : E × ℝ => H z.1) (g := Prod.snd)
        (hd.self_of_nhds.comp ((u,(0:ℝ)),(0:ℝ)) (f := fun z => (z.1.1,z.2)) (by fun_prop))
        contDiffAt_snd _
    have ht : ∀ᶠ z in 𝓝 (u,(0:ℝ)), ‖L z‖ < ‖L (u,0)‖+1 :=
      hc.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨_,hd.and ht,?_⟩
    filter_upwards [eventually_ge_atTop (‖L (u,0)‖+1)] with C hC y hy _ _
    exact ⟨hy.1,hy.2.le.trans hC⟩
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with C hc hC
  filter_upwards [hc] with r hr u hu p hp e he
  have ht (t) (hm : t ∈ Icc 0 e) : P C (p,t) := by
    have hv : (p,t) ∈ ball (u,(0:ℝ)) r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_nonneg hm.1]
      exact ⟨hp,hm.2.trans_lt he.2⟩
    exact hr (u,0) ⟨hu,rfl⟩ _ hv _ hv
  exact trunc_remainder he.1 hC (fun t hm => (ht t hm).1.comp t (f := fun x => (p,x))
    (by fun_prop)) (fun t hm => (ht _ hm).2)

end ReturnLaws
