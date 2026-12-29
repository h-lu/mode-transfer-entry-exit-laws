module

public import Statement
public import Proofs.PerronIteration

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Convergence and uniqueness in the first exponential weight -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}
namespace Scheme
open Split
variable {F : Scheme n} {f g : ℝ → Vec n} {z : Data}

theorem decay_zero (r : ℝ) :
    Tendsto (fun i : ℕ => r * (1/2:ℝ)^i) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r

theorem state_diff (hf : Load f F.ν D) (hg : Load g F.ν M) (z : Data) (t : ℝ) :
    ‖F.H.state z f t - F.H.state z g t‖ = ‖F.H.past (fun x => f x - g x) t‖ := by
  rw [F.H.state_eq,F.H.state_eq,add_sub_add_left_eq_sub,← map_sub,F.margin.sub hf hg]
  simp [lift,Prod.norm_def]

theorem closer (hf : Load f F.ν D) (hg : Load g F.ν M) (z : Data)
    (h : Load (fun t => f t - g t) F.ν R) :
    Load (fun t => F.step z f t - F.step z g t) F.ν (R*(1/2)) := by
  have hh := h.nonneg
  refine ⟨by positivity,(step_load z hf).cont.sub (step_load z hg).cont,?_⟩
  intro t _
  apply (F.tiny.lip F.margin.degree _ _).trans
  rw [state_diff hf hg]
  apply le_trans (mul_le_mul_of_nonneg_left (F.margin.estimate h t) F.positive.le)
  linarith only [mul_le_mul_of_nonneg_right F.contract
    (show 0 ≤ R*Real.exp (F.ν*t) by positivity)]

theorem successive (F : Scheme n) (z : Data) (i : ℕ) :
    Load (fun t => F.iterate i z t - F.iterate (i+1) z t) F.ν (F.ε*(1/2)^i) := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    refine Load.of_bounded F.margin.pos F.positive.le
      (((F.regular 0).cont z).sub ((F.regular 1).cont z)) ?_
    intro t _
    rw [iterate,zero_sub,norm_neg]
    exact F.tiny.value _
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    exact closer ((F.regular i).load z) ((F.regular (i+1)).load z) z ih

theorem successive_dist (F : Scheme n) (z : Data) (ht : 0 ≤ t) (i : ℕ) :
    dist (F.iterate i z t) (F.iterate (i+1) z t) ≤ F.ε * Real.exp (F.ν*t) * (1/2)^i := by
  rw [dist_eq_norm,mul_right_comm]
  exact (F.successive z i).bound t ht

def source (F : Scheme n) (z : Data) (t : ℝ) :=
  limUnder atTop (fun i => F.iterate i z t)

theorem tends (F : Scheme n) (z : Data) (ht : 0 ≤ t) :
    Tendsto (fun i => F.iterate i z t) atTop (𝓝 (F.source z t)) :=
  (cauchySeq_of_le_geometric (1/2) _ (by norm_num) (F.successive_dist z ht)).tendsto_limUnder

theorem error (F : Scheme n) (z : Data) (ht : 0 ≤ t) (i : ℕ) :
    ‖F.iterate i z t - F.source z t‖ ≤ 2*F.ε*(1/2)^i * Real.exp (F.ν*t) := by
  rw [← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ)<1)
    (F.successive_dist z ht) (F.tends z ht) i).trans_eq (by ring)


theorem source_load (F : Scheme n) (z : Data) : Load (F.source z) F.ν F.ε := by
  have hp := F.positive
  refine ⟨hp.le,?_,?_⟩
  · intro t ht
    have hh : TendstoUniformlyOn (fun i => F.iterate i z) (F.source z) atTop (Icc 0 (t+1)) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro δ hδ
      filter_upwards [(decay_zero (2*F.ε*Real.exp (F.ν*(t+1)))).eventually
        (gt_mem_nhds hδ)] with i hi u hu
      rw [dist_comm,dist_eq_norm]
      refine (F.error z hu.1 i).trans_lt (lt_of_le_of_lt ?_ hi)
      rw [mul_right_comm (2*F.ε) (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hu.2 F.margin.pos.le)) (by positivity)
    have hi : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
    apply (hh.continuousOn (Eventually.of_forall (fun i =>
      ((F.regular i).cont z).mono Icc_subset_Ici_self)).frequently _ hi).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by linarith : t < t+1))] with x hx hy
    exact ⟨hx,le_of_lt hy⟩
  intro t ht
  exact le_of_tendsto (F.tends z ht).norm (Eventually.of_forall fun i =>
    ((F.regular i).load z).bound t ht)

theorem error_load (F : Scheme n) (z : Data) (i : ℕ) :
    Load (fun t => F.iterate i z t - F.source z t) F.ν (2*F.ε*(1/2)^i) :=
  ⟨by have h := F.positive; positivity,((F.regular i).cont z).sub (F.source_load z).cont,
    fun _ ht => F.error z ht i⟩

theorem state_error (F : Scheme n) (z : Data) (i : ℕ) (t : ℝ) :
    ‖F.H.state z (F.iterate i z) t - F.H.state z (F.source z) t‖ ≤
      (gain F.ν F.C * (2*F.ε) * Real.exp (F.ν*t)) * (1/2)^i := by
  rw [state_diff ((F.regular i).load z) (F.source_load z)]
  exact (F.margin.estimate (F.error_load z i) t).trans_eq (by ring)

theorem fixed (F : Scheme n) (z : Data) (ht : 0 ≤ t) :
    F.source z t = F.step z (F.source z) t := by
  have hh : Tendsto (fun i => F.H.state z (F.iterate i z) t) atTop
      (𝓝 (F.H.state z (F.source z) t)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => F.state_error z i t) (decay_zero _))
  have hf := (F.tends z ht).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hf (F.tiny.smooth.continuous.continuousAt.tendsto.comp hh)

theorem unique (hf : Load f F.ν D) (h : ∀ t ≥ 0, f t = F.step z f t) :
    EqOn f (F.source z) (Ici 0) := by
  have hh (i : ℕ) : Load (fun t => F.iterate i z t - f t) F.ν (F.ε*(1/2)^i) := by
    induction i with
    | zero =>
      rw [pow_zero,mul_one]
      refine Load.of_bounded F.margin.pos F.positive.le (((F.regular 0).cont z).sub hf.cont) ?_
      intro t ht
      rw [iterate,zero_sub,norm_neg,h t ht]
      exact F.tiny.value _
    | succ i ih =>
      have hl := closer ((F.regular i).load z) hf z ih
      rw [pow_succ,← mul_assoc]
      refine ⟨hl.nonneg,((F.regular (i+1)).cont z).sub hf.cont,fun t ht => ?_⟩
      rw [h t ht]
      exact hl.bound t ht
  intro t ht
  have hg : Tendsto (fun i => F.iterate i z t) atTop (𝓝 (f t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun i => ((hh i).bound _ ht).trans_eq (mul_right_comm _ _ _)) (decay_zero _)
  exact tendsto_nhds_unique hg (F.tends z ht)

end Scheme
end Perron
end ReturnLaws
