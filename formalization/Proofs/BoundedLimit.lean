module

public import Statement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smoothness of uniform limits under a spare derivative bound -/

namespace SmoothLimit
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k j n : ℕ} {C D ε r : ℝ} {f g : E → F} {u : ℕ → E → F}

theorem remainder (hf : ContDiff ℝ 2 f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ C*‖y-x‖*‖y-x‖ := by
  have h' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : ∀ t, ‖fderiv ℝ (fderiv ℝ f) t‖ ≤ C := fun t => by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact hb t
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun t _ => hf.differentiable (by norm_num) t) _
    (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall,dist_eq_norm])
  intro t ht
  rw [Metric.mem_closedBall,dist_eq_norm] at ht
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => h'.differentiable one_ne_zero t) (fun t _ => hd t) (mem_univ x) (mem_univ t)
      ).trans (mul_le_mul_of_nonneg_left ht hC)

theorem interpolate (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hC : 0 ≤ C)
    (hf' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (hg' : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C)
    (hd : ∀ x, ‖f x - g x‖ ≤ D) (hr : 0 < r) (hε : 0 < ε) (hc : 2*C*r*r+2*D ≤ r*ε)
    (x : E) : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro v hv
  let y := x+r • v
  have hs : y-x = r • v := add_sub_cancel_left _ _
  have hn : ‖y-x‖ = r := by rw [hs,norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le]
  have h₁ := remainder hf hC hf' x y
  have h₂ := remainder hg hC hg' x y
  rw [hn] at h₁ h₂
  have hh := norm_sub_le (f y-g y) (f x-g x)
  have ht := norm_sub_le (f y - f x - fderiv ℝ f x (y-x)) (g y - g x - fderiv ℝ g x (y-x))
  have he : ‖(fderiv ℝ f x - fderiv ℝ g x) (y-x)‖ ≤ r*ε := by
    rw [sub_apply,show fderiv ℝ f x (y-x) - fderiv ℝ g x (y-x) =
      ((f y-g y)-(f x-g x)) -
      ((f y - f x - fderiv ℝ f x (y-x)) - (g y - g x - fderiv ℝ g x (y-x))) by abel]
    apply (norm_sub_le _ _).trans
    linarith only [hh,ht,hd x,hd y,h₁,h₂,hc]
  rw [hs,map_smul,norm_smul,Real.norm_of_nonneg hr.le] at he
  exact (mul_le_mul_iff_right₀ hr).mp he


omit [NormedSpace ℝ F] in
theorem uniform_of_cauchy {A : Type} {u : ℕ → A → F} [CompleteSpace F]
    (h : UniformCauchySeqOn u atTop univ) :
    ∃ f, TendstoUniformly u f atTop := by
  choose f hf using fun x => cauchySeq_tendsto_of_complete (h.cauchySeq (mem_univ x))
  exact ⟨f,tendstoUniformlyOn_univ.mp (h.tendstoUniformlyOn_of_tendsto fun x _ => hf x)⟩

theorem derivative_cauchy (hu : UniformCauchySeqOn u atTop univ)
    (hd : ∀ n, ContDiff ℝ 2 (u n)) (hC : 0 < C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ 2 (u n) x‖ ≤ C) :
    UniformCauchySeqOn (fun n => fderiv ℝ (u n)) atTop univ := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  let r := ε/(8*C)
  have hr : 0 < r := by unfold r; positivity
  have he : 2*C*r*r + 2*(r*ε/8) ≤ r*(ε/2) := by
    unfold r; field_simp; linarith
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu (r*ε/8) (by positivity)
  refine ⟨N,fun m hm n hn x _ => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact interpolate (hd m) (hd n) hC.le (hb m) (hb n) (fun y => by
    rw [← dist_eq_norm]; exact (hN m hm n hn y (mem_univ _)).le) hr (half_pos hε) he x

theorem derivative_uniform [CompleteSpace F] (hu : TendstoUniformly u f atTop)
    (hd : ∀ n, ContDiff ℝ 2 (u n)) (hC : 0 < C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ 2 (u n) x‖ ≤ C) :
    Differentiable ℝ f ∧ TendstoUniformly (fun n => fderiv ℝ (u n)) (fderiv ℝ f) atTop := by
  have ht := tendstoUniformlyOn_univ.mpr hu
  obtain ⟨g,hg⟩ := uniform_of_cauchy (derivative_cauchy ht.uniformCauchySeqOn hd hC hb)
  have hh := hasFDerivAt_of_tendstoUniformly hg
    (fun n x => ((hd n).differentiable (by norm_num) x).hasFDerivAt)
    (fun x => ht.tendsto_at (mem_univ x))
  exact ⟨fun x => (hh x).differentiableAt,by rwa [show fderiv ℝ f = g from funext fun x => (hh x).fderiv]⟩

theorem smooth [CompleteSpace F] (hu : TendstoUniformly u f atTop)
    (hd : ∀ n, ContDiff ℝ (k+1:ℕ) (u n))
    (hb : ∀ j, 1 ≤ j → j ≤ k+1 → ∃ C > 0, ∀ n x, ‖iteratedFDeriv ℝ j (u n) x‖ ≤ C) :
    ContDiff ℝ k f := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hu.continuous (Eventually.of_forall (fun n => (hd n).continuous)).frequently
  | succ k ih =>
    obtain ⟨C,hC,hb'⟩ := hb 2 (by decide) (by omega)
    obtain ⟨hf,ht⟩ := derivative_uniform hu (fun n => (hd n).of_le (by
      exact_mod_cast (show (2:ℕ) ≤ k+1+1 by omega))) hC hb'
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨hf,by simp,ih ht (fun n => (hd n).fderiv_right (by simp)) ?_⟩
    intro j _ hj
    simpa only [norm_iteratedFDeriv_fderiv] using hb (j+1) (by omega) (by omega)

end SmoothLimit
end ReturnLaws
